from contextlib import redirect_stdout
from io import StringIO

def report(progress):
    buf = StringIO()
    with redirect_stdout(buf):
        print("total,", end="")
        progress()
        print("42", end="")
    return buf.getvalue()

def tick():
    print(".", end="")

csv = report(tick)
print(" | " + csv)
