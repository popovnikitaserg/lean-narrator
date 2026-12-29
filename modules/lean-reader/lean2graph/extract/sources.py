import os
from pathlib import Path


def project_sources(root: Path) -> list[Path]:
    sources = []
    for directory, subdirs, files in os.walk(root):
        subdirs[:] = [name for name in subdirs if name not in {".lake", ".git"}]
        sources.extend(
            Path(directory) / name
            for name in files
            if name.endswith(".lean") and name != "lakefile.lean"
        )
    return sorted(sources)
