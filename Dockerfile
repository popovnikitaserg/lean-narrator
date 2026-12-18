FROM python:3.12-slim

ENV PYTHONUNBUFFERED=1 \
    APP_HOST=0.0.0.0 \
    WORKSPACE_DIR=/app/workspaces \
    RESULTS_DIR=/app/results \
    SHARED_LEAN_DIR=/app/shared/lean \
    DATABASE_URL=sqlite:////app/data/lean_narrator.db \
    PATH=/opt/elan/bin:${PATH}

WORKDIR /app
RUN apt-get update && apt-get install -y --no-install-recommends ca-certificates curl git unzip && rm -rf /var/lib/apt/lists/*
RUN curl --proto '=https' --tlsv1.2 -sSf https://raw.githubusercontent.com/leanprover/elan/master/elan-init.sh -o /tmp/elan-init.sh \
    && ELAN_HOME=/opt/elan sh /tmp/elan-init.sh -y --default-toolchain none --no-modify-path \
    && rm /tmp/elan-init.sh

COPY requirements.txt /app/requirements.txt
RUN pip install --no-cache-dir -r /app/requirements.txt

COPY app /app/app
COPY modules /app/modules
RUN pip install --no-cache-dir -e /app/modules/lean-reader

RUN useradd --create-home --uid 10001 appuser
RUN mkdir -p /app/workspaces /app/results /app/data /app/shared/lean \
    && chown -R appuser:appuser /app

USER appuser
EXPOSE 8000
CMD ["python", "-m", "uvicorn", "app.main:app", "--host", "0.0.0.0", "--port", "8000"]
