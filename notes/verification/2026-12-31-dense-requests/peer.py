def every(period):
    def ask():
        return 10

    def run():
        xs = [0]*1024
        n = 0
        for i in range(2048):
            xs[0] += 1
            middle = xs[0]
            xs[0] += 2
            if i % period == 0:
                n += ask() + middle
        return xs[0]+n
    return run


def int_state():
    s = 0

    def ask(i):
        nonlocal s
        s += 1
        return i+10

    xs = [0]*1024
    n = 0
    for i in range(2048):
        xs[0] += 1
        middle = xs[0]
        xs[0] += 2
        n += ask(i) + middle
    return xs[0]+n+s


def double():
    s = 0

    def ask():
        nonlocal s
        s += 1
        return s-1

    n = 0
    for i in range(2048):
        n += ask()
        n += ask()
    return n+s


cases = dict(every1=every(1), every2=every(2), every64=every(64),
             intStateSaved=int_state, double=double)
