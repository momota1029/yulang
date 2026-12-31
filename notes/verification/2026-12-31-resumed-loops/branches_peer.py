def branch(first, second=-1):
    def run(xs, start, n):
        for i in range(start, 2048):
            xs[0] += 1
            middle = xs[0]
            xs[0] += 2
            if i == first or i == second:
                return run(xs.copy(), i+1, n+middle+10) + run(xs, i+1, n+middle+20)
        return xs[0]+n
    return lambda: run([0]*1024, 0, 0)


cases = dict(twice0=branch(0), twice2=branch(2), twice2000=branch(2000),
             split3=branch(2, 3), split1024=branch(2, 1024))
