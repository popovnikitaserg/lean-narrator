from sqlalchemy.orm import DeclarativeBase, Mapped, mapped_column
from sqlalchemy import String, Text, Integer


class Base(DeclarativeBase):
    pass


class Analysis(Base):
    __tablename__ = "analyses"

    id: Mapped[str] = mapped_column(String(36), primary_key=True)
    status: Mapped[str] = mapped_column(String(20), default="queued")
    stage: Mapped[str] = mapped_column(String(40), default="queued")
    message: Mapped[str] = mapped_column(Text, default="")
    progress: Mapped[int] = mapped_column(Integer, default=0)
    audience: Mapped[str] = mapped_column(String(40), default="all")
    declaration: Mapped[str | None] = mapped_column(String(255), nullable=True)
    polish: Mapped[int] = mapped_column(Integer, default=0)
    input_name: Mapped[str] = mapped_column(String(255), default="")
    input_kind: Mapped[str] = mapped_column(String(20), default="")
    created_at: Mapped[str] = mapped_column(String(40))
    updated_at: Mapped[str] = mapped_column(String(40))
    error: Mapped[str | None] = mapped_column(Text, nullable=True)

