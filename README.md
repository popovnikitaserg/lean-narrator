# Lean Proof Narrator

Единый backend-сервис, который принимает `.lean`-файл или ZIP Lean/Lake-проекта,
запускает оригинальный Lean Reader (`lean2graph`) для построения proof-графа,
затем передаёт граф оригинальному Proof Narrator для генерации нарратива.

## Архитектура

- `app/api` — REST API FastAPI и Pydantic-схемы.
- `app/core/pipeline.py` — последовательный оркестратор подготовки, анализа и генерации.
- `app/services/project_manager.py` — безопасная распаковка ZIP и подготовка входа.
- `app/services/lean_environment_manager.py` — pinned Lean environments, shared Lake packages,
  официальный Mathlib cache, fingerprint, блокировки, контроль целостности и GC.
- `app/services/lean_analyzer.py` — адаптер к CLI `lean2graph`.
- `app/services/narrative_generator.py` — адаптер к `python -m narrator --lean2graph`.
- `app/workers` — локальная очередь с ограничением параллелизма.
- `app/storage` — SQLite метаданных и файловое хранение артефактов.
- `modules/lean-reader` — исходный модуль Lean Reader; добавлен отсутствовавший
  `lean2graph.build`, нужный CLI и его тестам, а чтение lock metadata приведено к
  фактическому Lake manifest формату.
- `modules/proof_narrator` — неизменённый исходный модуль Proof Narrator.

Подробная схема интеграции: [docs/ARCHITECTURE.md](docs/ARCHITECTURE.md).

## Требования

- Python 3.11+;
- для локальной установки — `make`, `git` и `curl` (если `elan` ещё не установлен);
  команды `lean` и `lake` предоставляются выбранным Lean toolchain;
- Docker образ содержит `elan`, а устанавливаемые toolchains и зависимости живут в постоянном volume;
- внешний API-ключ нужен только для опциональной LLM-полировки.

## Локальная установка

Из корня репозитория подготовьте `elan`:

```bash
make setup
```

Команда использует уже установленный `elan` из `PATH`, `$ELAN_HOME/bin` или
`~/.elan/bin`. Если его нет, установщик скачает `elan` в `$ELAN_HOME`
(по умолчанию `~/.elan`) без `sudo` и изменения файлов профиля оболочки.
Повторный запуск проверяет установленную версию. При первом анализе сервер
устанавливает нужную версию Lean в общий каталог `SHARED_LEAN_DIR`.

Затем подготовьте Python-окружение и запустите сервер:

```bash
python3 -m venv .venv
. .venv/bin/activate
pip install -r requirements.txt
pip install -e modules/lean-reader
test -f .env || cp .env.example .env
python -m uvicorn app.main:app --env-file .env --host 127.0.0.1 --port 8000
```

Если `elan` находится в нестандартном каталоге, укажите абсолютный путь в
`ELAN_EXECUTABLE` в `.env`. Для проверки этого же пути в setup вызовите
`make setup ELAN_EXECUTABLE=/абсолютный/путь/к/elan`.

Swagger UI: `http://127.0.0.1:8000/docs`.

## Веб-интерфейс

После запуска сервера страница доступна на `http://127.0.0.1:8000/`. Показать её без Lean можно через `python tools/demo_server.py`. Подробности: [docs/WEB_UI.md](docs/WEB_UI.md).

## Docker

```bash
docker compose up --build
```

API доступен на `http://127.0.0.1:8000`. Контейнер запускается непривилегированным
пользователем. Проекты, результаты, БД и общий Lean store находятся в отдельных
именованных Docker volumes; пересоздание контейнера не удаляет кэш Mathlib.

## API

Загрузить `.lean` файл:

```bash
curl -X POST http://127.0.0.1:8000/api/v1/analyses \
  -F "file=@Main.lean" \
  -F "audience=student" \
  -F "declaration=Main.myTheorem"
```

Ответ:

```json
{"analysis_id":"uuid","status":"queued"}
```

Получить статус:

```bash
curl http://127.0.0.1:8000/api/v1/analyses/<uuid>
```

Получить нарратив и trace:

```bash
curl http://127.0.0.1:8000/api/v1/analyses/<uuid>/result
```

Получить граф:

```bash
curl http://127.0.0.1:8000/api/v1/analyses/<uuid>/graph
```

Получить список артефактов:

```bash
curl http://127.0.0.1:8000/api/v1/analyses/<uuid>/files
```

Проверки:

```bash
curl http://127.0.0.1:8000/health
curl http://127.0.0.1:8000/ready
```

Поддерживаемые аудитории: `all`, `school`, `student`, `phd`,
`combinatorics`, `algebra`. Aliases: `plain` → `student`, `formal` → `phd`.

Для загрузки ZIP:

```bash
curl -X POST http://127.0.0.1:8000/api/v1/analyses \
  -F "file=@lean-project.zip" \
  -F "audience=all"
```

## Форматы результата

- `narrative/*.md` — текст нарратива;
- `narrative/*.annotated.md` — текст с метками узлов;
- `narrative/*.trace.json` — предложения, привязка к узлам и проверка;
- `narrative/*.plan.md` — план изложения;
- `graph/declaration_dag.full.json` — declaration graph Lean;
- `narrative/*.graph.json` — graph нарратора;
- `metadata.json` и `report.json` — метаданные и trace.

## LLM-полировка

Передайте `polish=true` в multipart-запросе и задайте `ANTHROPIC_API_KEY` или
`LLM_API_KEY`. Без ключа или установленного пакета `anthropic` Proof Narrator
продолжит выдавать детерминированный текст без полировки.

```bash
curl -X POST http://127.0.0.1:8000/api/v1/analyses \
  -F "file=@Main.lean" \
  -F "audience=plain" \
  -F "polish=true"
```

## Конфигурация

Основные параметры задаются переменными окружения; пример находится в `.env.example`.
Значения ограничивают upload/archive size, число параллельных задач, timeout,
пути хранилища и параметры исполняемых файлов Lean.

### Shared Lean Dependency Store

`SHARED_LEAN_DIR` по умолчанию указывает на `shared/lean`. В нём создаются:

```text
shared/lean/
  toolchains/             # elan toolchains и метаданные их установки
  environments/<hash>/    # закреплённые пакеты, manifest и metadata
  package-sources/<hash>/ # Git-исходники по URL и точному commit SHA
  mathlib-cache/           # официальный MATHLIB_CACHE_DIR (.ltar cache)
  lake-artifact-cache/     # Lake LAKE_ARTIFACT_CACHE
  locks/                   # межпроцессные file locks
  resolutions/             # результат разрешения закреплённых standalone inputs
```

Fingerprint учитывает конкретный commit Mathlib, полный набор транзитивных package
ревизий, Lean toolchain и платформу. Lake manifest lock остаётся источником точных
ревизий; при его отсутствии для пользовательского проекта с зависимостями анализ
останавливается с диагностикой, а не запускает `lake update`. Исключение —
синтетический проект для одиночного `.lean`: его Mathlib pin явно задаётся
`STANDALONE_MATHLIB_REVISION` (по умолчанию `v4.34.1`), toolchain —
`STANDALONE_LEAN_TOOLCHAIN`.

Git-исходники переиспользуются между окружениями с разными manifest, если совпадают
URL и commit SHA. Кэш пополняется и из уже готовых окружений. Он хранит только
Git-репозиторий; рабочие деревья и артефакты сборки остаются раздельными.

Пакеты первого окружения подготавливаются один раз, Mathlib cache загружается
официальной командой `lake exe cache get` в `MATHLIB_CACHE_DIR`. Затем dependency
каталог публикуется атомарно и становится read-only. Новый workspace получает
записываемую копию пакетов и готовых артефактов, чтобы Lake мог достраивать модули.
Lake дополнительно использует общий
`LAKE_ARTIFACT_CACHE`. Одинаковые fingerprint переиспользуют то же окружение;
разные toolchain или locked revisions получают независимые каталоги.

Очистка общих окружений никогда не происходит при обычной обработке задач.
Команду можно запустить вручную:

```bash
.venv/bin/python -m app.services.lean_environment_manager --older-than-days 30
```

Учитывается дата последнего использования; активные environment leases и блокировки
защищают окружение от удаления. Значение `LEAN_ENVIRONMENT_RETENTION_DAYS=0`
отключает очистку по умолчанию. В Docker shared store — отдельный постоянный volume
`lean-narrator-shared-lean`.

## Тесты

```bash
pip install -r requirements.txt
pip install 'modules/lean-reader[test]'
python -m pytest -q tests
python -m unittest discover -s modules/proof_narrator/tests -t modules/proof_narrator
```

Unit tests shared store моделируют команды Lake/Git, проверяя отсутствие повторных
cache downloads, fingerprint separation, файловые блокировки, restart reuse,
read-only публикацию и GC. Полная загрузка Mathlib в тестах не требуется.

Для реального Lean/Lake-проекта приложение использует его `lean-toolchain` и
`lake-manifest.json`, не меняя оригинальный input. Lake пишет в локальный
`.lake/packages` рабочего проекта, поэтому для него нужно место на диске.
Lake path dependencies пока не публикуются в shared store: для них приложение
возвращает явную ошибку вместо некорректного общего окружения.

## Диагностика

- `Повреждённый ZIP-архив` — вход не является допустимым ZIP.
- `Архив содержит небезопасный путь` — обнаружен абсолютный путь или `..`.
- `Lean Reader завершился с ошибкой` — проверьте лог build и project toolchain.
- `elan` / toolchain error — выполните `make setup` и проверьте доступ к сети для установки toolchain.
- missing `lake-manifest.json` при наличии Lake dependencies — добавьте lock-файл,
  чтобы версии не обновлялись автоматически.
- cache get может быть недоступен; если возможно, анализатор попробует собрать
  pinned зависимости из исходников и сохранит warning в metadata окружения.
- `объявление найдено 0 раз` — проверьте параметр `declaration`.
- при таймауте задача помечается `failed`, а диагностический текст сохраняется в API.
