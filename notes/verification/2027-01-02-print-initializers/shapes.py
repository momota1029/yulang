"""Count short candidate lengths in the x86-64 Linux distribution at link entry."""
from collections import Counter
import gdb


def words(address, length, fmt="Q"):
    width = 4 if fmt == "I" else 8
    return gdb.selected_inferior().read_memory(address, length * width).cast(fmt)


class Shapes(gdb.Breakpoint):
    def stop(self):
        tag, data, _, _, private = words(int(gdb.parse_and_eval("$rsi")), 5)
        assert tag == 2
        cap, code, count, rows, offsets, length, tables, entries, used = words(data, 9)
        assert 0 < private < length - 1 <= rows and 32 <= used <= tables
        assert count <= cap and length < 1 << 18
        columns = words(offsets, 2 * length, "I")
        ends = columns[::2]
        assert ends[0] == 0 and ends[-1] == count
        widths = Counter()
        for i in range(length - private, length):
            width = ends[i] - ends[i - 1]
            assert width >= 0
            widths[width if columns[2*i+1] < 32 else -1] += 1
        print("private", private, count, widths[2], widths[4], widths[6],
              private - widths[2] - widths[4] - widths[6])
        return False


gdb.execute("set disable-randomization off")
gdb.execute("set language c")
Shapes("'<yu_core::recursive::branch::image::Image>::link'", internal=True)
gdb.execute("run")
