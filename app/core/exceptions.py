class AppError(Exception):
    pass


class ValidationAppError(AppError):
    pass


class PipelineError(AppError):
    pass

