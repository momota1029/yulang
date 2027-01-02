"""Observe the undispatched Image at link entry in these x86-64 release builds."""
import gdb


def words(address, n, kind="Q"):
    width = 4 if kind == "I" else 8
    return gdb.selected_inferior().read_memory(address, n * width).cast(kind)


class Table(gdb.Breakpoint):
    def stop(self):
        # Rust 1.100.1, System V AMD64. The indirect return is in rdi.
        tag, data, ptr, size, private = words(int(gdb.parse_and_eval("$rsi")), 5)
        if tag == 0:
            assert 0 < private < size <= data < 1 << 18
            bodies = words(ptr, size * 5)
            caps, lengths = bodies[2::5], bodies[4::5]
            assert all(n <= c for n, c in zip(lengths, caps))
            print("inventory owned", private, size, sum(lengths), sum(caps),
                  sum(c > 0 for c in caps), 40 * data)
        else:
            assert tag == 2
            cap, code, count, rows, offsets, length, tables, entries, used = words(data, 9)
            assert 0 < private < length - 1 <= rows and 32 <= used <= tables
            assert count <= cap and length < 1 << 18
            pairs = words(offsets, 2 * length, "I")
            ends = pairs[::2]
            assert ends[0] == 0 and ends[-1] == count and all(i < used for i in pairs[1::2])
            assert all(a <= b for a, b in zip(ends, ends[1:]))
            print("inventory packed", private, length - 1, count, cap, int(cap > 0),
                  8 * rows + 16 * tables + 72)
        return False


gdb.execute("set disable-randomization off")
gdb.execute("set language c")
Table("'<yu_core::recursive::branch::image::Image>::link'", internal=True)
gdb.execute("run")
