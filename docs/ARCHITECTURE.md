# Архитектура Lean Proof Narrator

## Поток данных

```text
multipart upload
  -> API
  -> Project Manager
  -> локальная очередь
  -> Worker
  -> LeanEnvironmentManager
  -> pinned shared Lake environment
  -> Lean Analyzer Adapter
  -> lean2graph
  -> run graphs
  -> Narrative Generator Adapter
  -> proof_narrator
  -> SQLite metadata + result files
  -> REST API
```

## Основные компоненты

`Project Manager` сохраняет вход в отдельной workspace задачи, проверяет имя,
размер и формат. ZIP распаковывается с проверкой Zip Slip и лимитом общего размера.
Lean-проект обнаруживается по `lakefile.lean`, `lakefile.toml`, `lean-toolchain`
или по расположению `.lean` файлов.

`LeanEnvironmentManager` копирует вход в изолированный workspace, читает
`lean-toolchain` и `lake-manifest.json`, вычисляет fingerprint из toolchain, locked
транзитивных package revisions, Mathlib commit и платформы. Для lock-файла без
готового окружения получает эксклюзивный `flock`, повторно проверяет store, получает
официальный Mathlib cache через `lake exe cache get`, собирает зависимости, затем
атомарно публикует package каталог как read-only. Работающий анализ удерживает
shared lease; ручной GC получает неблокирующий exclusive lock и не удаляет активные
окружения. В Docker toolchains, Mathlib cache и shared environments живут в
постоянном `lean-narrator-shared-lean` volume.

`LeanAnalyzerAdapter` запускает оригинальный CLI `lean2graph` на этой изолированной
копии без импорта внутренних алгоритмов адаптируемого модуля. Каталог
`.lake/packages` в workspace доступен для записи. Для готового окружения он
копируется вместе с артефактами, чтобы Lake мог собрать недостающие модули
без изменения общего кэша.
Результатом является `run_dir` с
`run_manifest.json`, declaration DAG и proof-графами.

В `modules/lean-reader` восстановлен отсутствовавший `lean2graph.build`, который
импортировался CLI и покрыт существующим `tests/test_build.py`. Адаптер builder
также читает современные Lake manifests с `type`/`url` на верхнем уровне записи
пакета. Эти локальные изменения нужны для работоспособного запуска CLI и не
меняют алгоритмы извлечения Lean-графов.

`NarrativeGeneratorAdapter` запускает оригинальный `python -m narrator --lean2graph`
и сохраняет все генерируемые варианты, annotated-файлы, plan и trace. Формат графа
согласован через существующий `narrator/from_lean2graph.py`.

`AnalysisWorker` выполняет работу отдельным daemon-thread и ограничивает число
одновременно выполняемых pipeline-сценариев семафором. API не ждёт завершения
Lean-сборки. Состояние задач хранится в SQLite, артефакты — в файловой системе.

## Формат задач

На входе создаётся каталог:

```text
workspaces/<analysis_id>/
  input/
  project/
  graphs/
  intermediate/
  logs/
```

Результат:

```text
results/<analysis_id>/
  narrative/
  graph/
  metadata.json
  report.json
```

## Масштабирование

SQLite metadata хранится через SQLAlchemy. В дальнейшем реализация Storage
может быть заменена без изменения Pipeline. Очередь Worker имеет изолированный
интерфейс и может быть вынесена в отдельный процесс или заменена Redis/Celery.

Межпроцессные блокировки сделаны через Linux `flock`; один shared store должен
находиться на файловой системе, где `flock` и атомарный rename поддерживаются.
Для многосерверной установки lock layer следует заменить на distributed-lock backend.
