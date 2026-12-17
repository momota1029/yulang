"""A computation is a return value or a request with its own continuation."""


def req(payload):
    return payload, lambda value: value


def bind(term, after):
    if isinstance(term, int):
        return after(term)
    payload, k = term
    return payload, lambda answer: bind(k(answer), after)


def plus(term, right):
    return bind(term, lambda x: bind(right(), lambda y: x + y))
