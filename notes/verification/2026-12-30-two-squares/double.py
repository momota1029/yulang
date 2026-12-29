import sys
import time


def fib(n):
    x, y, sign = 0, 1, 1
    for bit in range(n.bit_length()-1, -1, -1):
        a, b = x*x, y*y
        even, odd = 2*(b-a-sign)-a, a+b
        if (n >> bit) & 1:
            x, y, sign = odd, even + odd, -1
        else:
            x, y, sign = even, odd, 1
    return x


if __name__ == "__main__":
    if hasattr(sys, "set_int_max_str_digits"):
        sys.set_int_max_str_digits(20000)
    start = int(sys.argv[1])
    for i in range(15):
        now = time.perf_counter_ns()
        x = fib(start+i)
        print(x, time.perf_counter_ns()-now)
