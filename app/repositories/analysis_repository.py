from sqlalchemy.orm import Session
from app.storage.models import Analysis


class AnalysisRepository:
    def __init__(self, session: Session) -> None:
        self.session = session

    def get(self, analysis_id: str) -> Analysis | None:
        return self.session.get(Analysis, analysis_id)

    def add(self, analysis: Analysis) -> Analysis:
        self.session.add(analysis)
        self.session.commit()
        self.session.refresh(analysis)
        return analysis

    def update(self, analysis: Analysis) -> None:
        self.session.commit()

