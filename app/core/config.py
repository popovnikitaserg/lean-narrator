from pathlib import Path
import os


class Settings:
    def __init__(self) -> None:
        self.app_env = os.getenv("APP_ENV", "development")
        self.app_host = os.getenv("APP_HOST", "127.0.0.1")
        self.app_port = int(os.getenv("APP_PORT", "8000"))
        self.database_url = os.getenv("DATABASE_URL", "sqlite:///./lean_narrator.db")
        self.workspace_dir = Path(os.getenv("WORKSPACE_DIR", "workspaces")).resolve()
        self.results_dir = Path(os.getenv("RESULTS_DIR", "results")).resolve()
        self.shared_lean_dir = Path(os.getenv("SHARED_LEAN_DIR", "shared/lean")).resolve()
        self.max_upload_size = int(os.getenv("MAX_UPLOAD_SIZE", str(100 * 1024 * 1024)))
        self.max_archive_size = int(os.getenv("MAX_ARCHIVE_SIZE", str(500 * 1024 * 1024)))
        self.max_concurrent_jobs = int(os.getenv("MAX_CONCURRENT_JOBS", "2"))
        self.job_timeout = int(os.getenv("JOB_TIMEOUT", "1200"))
        self.lean_reader_timeout = int(os.getenv("LEAN_READER_TIMEOUT", "7200"))
        self.lean_executable = os.getenv("LEAN_EXECUTABLE", "lean")
        self.lake_executable = os.getenv("LAKE_EXECUTABLE", "lake")
        self.elan_executable = os.getenv("ELAN_EXECUTABLE", "elan")
        self.standalone_lean_toolchain = os.getenv(
            "STANDALONE_LEAN_TOOLCHAIN", "leanprover/lean4:v4.34.1"
        )
        self.standalone_mathlib_revision = os.getenv(
            "STANDALONE_MATHLIB_REVISION", "v4.34.1"
        )
        self.lean_environment_retention_days = int(
            os.getenv("LEAN_ENVIRONMENT_RETENTION_DAYS", "0")
        )
        self.llm_api_key = os.getenv("LLM_API_KEY") or os.getenv("ANTHROPIC_API_KEY")
        self.log_level = os.getenv("LOG_LEVEL", "INFO")


settings = Settings()

