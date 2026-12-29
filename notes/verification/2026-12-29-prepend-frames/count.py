"""Count entries in queens and safe, including empty or failing tests."""


def search(n, q=1):
    def walk(col, placed, first):
        solutions = 0
        visits = 1
        if col == 0:
            return 1, 1
        for k in range(first, n+1):
            for d, x in enumerate(placed, 1):
                visits += 1
                if k in (x, x+d, x-d):
                    break
            else:
                visits += 1  # safe(_, _, [])
                found, cost = walk(col-1, (k,) + placed, 1)
                solutions += found
                visits += cost
            visits += 1  # queens with the next candidate
        return solutions, visits

    return walk(n, (), q)


if __name__ == "__main__":
    print("n,solutions,entries,entries_from_2")
    for n in range(4, 12):
        solutions, total = search(n)
        _, tail = search(n, 2)
        print(n, solutions, total, tail, sep=",")
