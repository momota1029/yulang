"""GDB for the x86-64 Linux release. No instrumentation in the measured binaries."""
import gdb
import os

footprint = os.environ.get("PRINT_RSS")


def stamp(key):
    pid, tid, _ = gdb.selected_thread().ptid
    with open(f"/proc/{pid}/task/{tid}/schedstat") as f:
        ns = int(f.read().split()[0])
    if not footprint:
        print("track", key, tid, ns)
        return
    with open(f"/proc/{pid}/smaps_rollup") as f:
        vals = {line.split(":")[0]: line.split()[1] for line in f if ":" in line}
    with open(f"/proc/{pid}/status") as f:
        peak = int(next(line.split()[1] for line in f if line.startswith("VmHWM:")))
    print("kib", key, peak, vals["Rss"], vals["Anonymous"], vals["AnonHugePages"])


class Return(gdb.FinishBreakpoint):
    def __init__(self, key):
        self.key = key
        super().__init__(gdb.newest_frame(), internal=True)

    def stop(self):
        stamp("end-" + self.key)
        return False


class Measure(gdb.Breakpoint):
    def __init__(self, key, symbol):
        self.key = key
        super().__init__("'" + symbol + "'", internal=True)

    def stop(self):
        stamp("start-" + self.key)
        # The argument registers and Vec layout are specific to this build.
        if self.key == "prepare":
            for reg in ("rdx", "rcx"):
                ptr = f"((unsigned long *)${reg})"
                print("column", int(gdb.parse_and_eval(ptr + "[2]")),
                      int(gdb.parse_and_eval(ptr + "[0]")))
        Return(self.key)
        return False


gdb.execute("set disable-randomization off")
gdb.execute("set language c")
if footprint:
    Measure("main", "yuami::main")
Measure("decode", "yu_core::effect::nominal::syntax::script::cache::print::decode")
# The last vector read before the program image, even if the image loader is inlined.
Measure("sites", "<<alloc::vec::Vec<_> as serde_core::de::Deserialize>::deserialize::"
        "VecVisitor<(usize, yu_core::effect::nominal::syntax::script::host::Labels)> "
        "as serde_core::de::Visitor>::visit_seq::<postcard::de::deserializer::SeqAccess"
        "<postcard::de::flavors::Slice>>")
Measure("link", "<yu_core::recursive::branch::image::Image>::link")
Measure("prepare", "<yu_core::effect::nominal::syntax::script::Script>::new")
Measure("inflate", "yu_core::effect::nominal::syntax::script::cache::print::tape::decode")
gdb.execute("run")
