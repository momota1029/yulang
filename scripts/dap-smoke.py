"""Drive a real stdio adapter, including stops that require a client reply."""
from contextlib import contextmanager
import json
from pathlib import Path
import subprocess
import sys
import tempfile
from threading import Timer


class Client:
    def __init__(self, process):
        self.process = process
        self.seq = self.received = 0

    def send(self, command, **args):
        self.seq += 1
        data = json.dumps(dict(seq=self.seq, type="request", command=command, arguments=args),
                          ensure_ascii=False).encode()
        self.process.stdin.write(f"Content-Length: {len(data)}\r\n\r\n".encode() + data)
        self.process.stdin.flush()
        return self.seq

    def receive(self):
        stream = self.process.stdout
        header = stream.readline()
        assert header.startswith(b"Content-Length: ") and stream.readline() == b"\r\n", header
        packet = json.loads(stream.read(int(header.split(b":")[1])))
        self.received += 1
        assert packet["seq"] == self.received, packet
        return packet

    def event(self, name):
        p = self.receive()
        assert p["type"] == "event" and p["event"] == name, p
        return p["body"]

    def response(self, seq, command, success=True):
        p = self.receive()
        assert p["type"] == "response" and p["request_seq"] == seq, p
        assert p["command"] == command and p["success"] is success, p
        return p["body"] if success else p["message"]

    def request(self, command, success=True, **args):
        return self.response(self.send(command, **args), command, success)

    def children(self, item, **args):
        return self.request("variables", variablesReference=item["variablesReference"], **args)["variables"]

    def configured(self, launch):
        self.request("configurationDone")
        self.response(launch, "launch")

    def stop(self, reason):
        event = self.event("stopped")
        assert event["reason"] == reason and event["threadId"] == 1, event
        return self.request("stackTrace", threadId=1)["stackFrames"]


@contextmanager
def adapter(**init):
    with subprocess.Popen([Path(sys.argv[1]).resolve(strict=True)], stdin=subprocess.PIPE,
                          stdout=subprocess.PIPE) as process:
        timeout = Timer(30, process.kill)
        timeout.start()
        try:
            client = Client(process)
            caps = client.request("initialize", adapterID="yulang-yumark", **init)
            assert caps["supportsConfigurationDoneRequest"]
            yield client
            client.request("disconnect")
            assert process.wait(timeout=5) == 0
        finally:
            timeout.cancel()
            if process.poll() is None:
                process.kill()


def inspect(file):
    file.write_bytes("""my twice x =
    my y = x + x
    y
say "開始"
my answer = twice 21
say answer
say: twice 3
""".replace("\n", "\r\n").encode())
    with adapter() as c:
        launch = c.send("launch", program=str(file), stopOnEntry=True)
        c.event("initialized")
        source = dict(path=str(file))
        points = c.request("setBreakpoints", source=source, breakpoints=[dict(line=i) for i in (5, 40)])
        assert [p["verified"] for p in points["breakpoints"]] == [True, False], points
        c.request("setBreakpoints", source=dict(path=str(file) + ".other"), breakpoints=[])
        c.configured(launch)
        assert c.stop("entry")[0]["line"] == 4
        assert c.request("threads")["threads"][0]["id"] == 1
        c.request("continue", threadId=1)
        assert c.event("output") == dict(category="stdout", output="開始\n")
        assert c.stop("breakpoint")[0]["line"] == 5
        c.request("stepIn", threadId=1)
        inner, outer = c.stop("step")
        assert (inner["name"], inner["line"], inner["column"]) == ("twice", 2, 5), inner
        assert outer["line"] == 5 and Path(outer["source"]["path"]) == file
        scope, = c.request("scopes", frameId=inner["id"])["scopes"]
        ref = scope["variablesReference"]
        assert c.request("variables", variablesReference=ref)["variables"] == [
            dict(name="x", value="21", variablesReference=0)]
        c.request("next", threadId=1)
        top = c.stop("step")[0]
        assert top["line"] == 3
        c.request("variables", success=False, variablesReference=ref)
        assert c.request("evaluate", expression="y", frameId=top["id"])["result"] == "42"
        c.request("evaluate", success=False, expression="say 123")
        c.request("stepOut", threadId=1)
        assert c.stop("step")[0]["line"] == 6
        assert c.request("evaluate", expression="answer")["result"] == "42"
        c.request("next", threadId=1)
        assert c.event("output")["output"] == "42\n"
        assert c.stop("step")[0]["line"] == 7
        c.request("next", threadId=1)
        assert c.event("output")["output"] == "6\n"
        assert c.event("exited")["exitCode"] == 0
        c.event("terminated")


def expand(file):
    file.write_text("""my $row = {name:"東京", scores:[(1,2), (3,4)]}
&row = {name:"京都", scores:[(5,6)]}
say $row
""", encoding="utf8")
    with adapter(supportsVariablePaging=True) as c:
        launch = c.send("launch", program=str(file))
        c.event("initialized")
        c.request("setBreakpoints", source=dict(path=str(file)), breakpoints=[dict(line=2)])
        c.configured(launch)
        frame = c.stop("breakpoint")[0]["id"]
        watch = c.request("evaluate", expression="&row", frameId=frame, context="watch")
        scope, = c.request("scopes", frameId=frame)["scopes"]
        assert scope["namedVariables"] == 1 and not c.children(scope, filter="indexed")
        row, = c.children(scope, filter="named")
        assert row["variablesReference"] == watch["variablesReference"] > 0
        assert row["namedVariables"] == watch["namedVariables"] == 2
        assert c.children(row, count=1)[0]["value"] == '"東京"'
        scores, = c.children(watch, start=1, count=0)
        assert scores["name"] == "scores" and scores["indexedVariables"] == 2
        assert c.children(row)[1] == scores
        assert not c.children(scores, filter="named")
        pair, = c.children(scores, filter="indexed", start=1, count=5)
        assert pair["name"] == "[1]" and pair["indexedVariables"] == 2
        assert [v["value"] for v in c.children(pair)] == ["3", "4"]
        c.request("scopes", success=False, frameId=pair["variablesReference"])
        c.request("next", threadId=1)
        c.stop("step")
        c.request("evaluate", success=False, expression="&row", frameId=frame)
        for old in (scope, row, scores, pair):
            c.request("variables", success=False, variablesReference=old["variablesReference"])
        updated = c.request("evaluate", expression="&row")
        assert c.children(updated)[0]["value"] == '"京都"'
        c.request("continue", threadId=1)
        assert c.event("output")["output"] == '{name: "京都", scores: [(5, 6)]}\n'
        assert c.event("exited")["exitCode"] == 0
        c.event("terminated")


def shadowed_lists(file):
    file.write_text("""my xs = [99,100]
my first xs =
    xs[0]
my result = first [1,2]
say result
""", encoding="utf8")
    with adapter(supportsVariablePaging=True) as c:
        launch = c.send("launch", program=str(file))
        c.event("initialized")
        c.request("setBreakpoints", source=dict(path=str(file)), breakpoints=[dict(line=3)])
        c.configured(launch)
        inner, outer = c.stop("breakpoint")
        argument = c.request("evaluate", frameId=inner["id"], expression="xs")
        global_xs = c.request("evaluate", frameId=outer["id"], expression="xs")
        assert [v["value"] for v in c.children(global_xs)] == ["99", "100"]
        assert [v["value"] for v in c.children(argument)] == ["1", "2"]
        c.request("continue", threadId=1)
        assert c.event("output")["output"] == "1\n"
        assert c.event("exited")["exitCode"] == 0
        c.event("terminated")


def large_list(file):
    file.write_text("my xs = [..1..1000000]\nsay xs[999999]\n", encoding="utf8")
    for paging in (True, False):
        with adapter(supportsVariablePaging=paging) as c:
            launch = c.send("launch", program=str(file))
            c.event("initialized")
            c.request("setBreakpoints", source=dict(path=str(file)), breakpoints=[dict(line=2)])
            c.configured(launch)
            c.stop("breakpoint")
            xs = c.request("evaluate", expression="xs")
            if paging:
                assert xs["indexedVariables"] == 1000000
                assert not c.children(xs, start=1000001)
                for invalid in (dict(start=-1), dict(count="ten"), dict(filter="bad"), dict(count=0)):
                    c.request("variables", success=False,
                              variablesReference=xs["variablesReference"], **invalid)
                page = c.children(xs, filter="indexed", start=999998, count=2)
            else:
                group = c.children(xs)[-1]
                subgroup = c.children(group)[-1]
                page = c.children(subgroup)[-2:]
            assert [v["name"] for v in page] == ["[999998]", "[999999]"]
            assert [v["value"] for v in page] == ["999999", "1000000"]
            assert all(v["variablesReference"] == 0 for v in page)
            c.request("continue", threadId=1)
            assert c.event("output")["output"] == "1000000\n"
            assert c.event("exited")["exitCode"] == 0
            c.event("terminated")


def errors(file):
    with adapter(linesStartAt1=False, columnsStartAt1=False) as c:
        file.write_text('say "unreachable"\nmy x =\n', encoding="utf8")
        error = c.request("launch", success=False, program=str(file))
        assert file.name in error, error
        file.write_text(r"""struct bag 'a { xs:list 'a } with:
    our p.fold z f = p.xs.fold z f
my b = bag {xs:[1,2,3]}
say "unreachable"
say: b.map: \i -> i * 2
""", encoding="utf8")
        error = c.request("launch", success=False, program=str(file))
        assert "outside the register debugger's supported subset" in error, error
        file.write_text('say "once"\nsay [4,5][2]\n', encoding="utf8")
        launch = c.send("launch", program=str(file))
        c.event("initialized")
        c.request("setBreakpoints", source=dict(path=str(file)), breakpoints=[dict(line=0)])
        c.configured(launch)
        top = c.stop("breakpoint")[0]
        assert top["line"] == top["column"] == 0
        c.request("continue", threadId=1)
        assert c.event("output")["output"] == "once\n"
        error = c.event("output")
        assert error["category"] == "stderr" and "out of bounds" in error["output"], error
        assert c.event("exited")["exitCode"] == 1
        c.event("terminated")


def preview(file):
    file.write_text('my x = "😀"; say: args::get()\nstd::time::clock::now()\n', encoding="utf8")
    with adapter() as c:
        launch = c.send("launch", program=str(file), args=["東京"], stopOnEntry=True)
        c.event("initialized")
        points = c.request("setBreakpoints", source=dict(path=str(file)),
                           breakpoints=[dict(line=1, condition="true")])
        assert not points["breakpoints"][0]["verified"]
        c.configured(launch)
        c.stop("entry")
        c.request("next", threadId=1)
        assert c.stop("step")[0]["column"] == 14
        c.request("continue", threadId=1)
        assert c.event("output") == dict(category="stdout", output="[東京]\n")
        error = c.event("output")
        assert error["category"] == "stderr" and "std::time::clock" in error["output"], error
        assert c.event("exited")["exitCode"] == 1
        c.event("terminated")


def interrupt(file):
    file.write_text("my $x = 0\nfor i in 0..10000000:\n    &x = i\nsay $x\n", encoding="utf8")
    with adapter() as c:
        launch = c.send("launch", program=str(file))
        c.event("initialized")
        source = dict(path=str(file))
        c.request("setBreakpoints", source=source, breakpoints=[dict(line=3)])
        c.configured(launch)
        c.stop("breakpoint")
        c.request("setBreakpoints", source=source, breakpoints=[])
        c.request("continue", threadId=1)
        c.request("pause", threadId=1)
        c.stop("pause")
        c.request("terminate")
        c.event("terminated")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("The smoke checks require Python assertions")
    with tempfile.TemporaryDirectory() as root:
        path = Path(root).resolve() / "デバッグ test.yu"
        inspect(path)
        expand(path)
        shadowed_lists(path)
        large_list(path)
        errors(path)
        preview(path)
        interrupt(path)
    print("release smoke: Yulang debug adapter ok")
