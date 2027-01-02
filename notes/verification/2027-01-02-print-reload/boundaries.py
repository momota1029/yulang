"""GDB for the x86-64 Linux release. No instrumentation in the measured binaries."""
import gdb


def stamp(key):
    pid, tid, _ = gdb.selected_thread().ptid
    with open(f"/proc/{pid}/task/{tid}/schedstat") as f:
        ns = int(f.read().split()[0])
    print("track", key, tid, ns)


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
        Return(self.key)
        return False


gdb.execute("set disable-randomization off")
gdb.execute("set language c")
Measure("decode", "yu_core::effect::nominal::syntax::script::cache::print::decode")
Measure("load", "<yu_core::recursive::branch::image::Image>::load_print")
Measure("link", "<yu_core::recursive::branch::image::Image>::link_with_types")
Measure("prepare", "<yu_core::effect::nominal::syntax::script::Script>::new")
Measure("inflate", "yu_core::effect::nominal::syntax::script::cache::print::tape::decode")
script = "<yu_core::effect::nominal::syntax::script::Script>"
args = "std::io::stdio::StdoutLock, yuami::invoke::{closure#16}::{closure#0}"
call = args + ", " + script + "::run_with_print_inputs<" + args + ">::{closure#0}"
Measure("execute", script + "::execute_with_roots::<" + call + ", "
        + script + "::execute<" + call + ">::{closure#0}>")
gdb.execute("run")
