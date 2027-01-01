"""Generate small, self-contained inputs for probe.rs --report."""

from pathlib import Path
import sys


HEADS = """our hop x = x
our first x y = x
our second x y = y
our choose b x y = if b: x else: y
"""

# Variant zero is a control without a call. Compare each script against
# its own original report, not against the report of a different variant.
ROUTES = [
    "(@)",
    "hop (@)",
    "hop (hop (hop (hop (@))))",
    "hop (second false (first (hop (@)) true))",
    "hop(hop(@))",
    "hop (choose true (hop (@)) (hop t))",
]


def cases():
    # The source and target of the private path can both be unknown. A
    # direct destructuring demand and a later consumer need not agree.
    for width in (2, 5, 13):
        fields = ",".join(f"x{i}" for i in range(width))
        nums = ",".join(str(i + 3) for i in range(width))
        for k, rhs in enumerate(ROUTES):
            path = rhs.replace("@", "t")
            for j, (result, input_) in enumerate([
                ("x0", nums),
                (f"(x{width-1},x0,x0,t)", nums),
                ("x0+1", "true," + nums[2:]),
                ("if x0: x1 else: x1", nums),
                ("x0", nums + ",9"),
                ("x0", nums + ".5"),
                ("x0.1", "(1,2)," + nums[2:]),
                ("x0[0]", "[3,4]," + nums[2:]),
                ("x0 x1", r"(\y -> y+1)," + nums[2:]),
            ]):
                body = f"{{my ({fields}) = {path}; {result}}}"
                yield f"tuple-{width:02}-{k}-{j}", f"our route t = {body}\nsay: route ({input_})"

    # Crossing TREE_LIMIT must not accidentally change the chosen fallback.
    for width in (116, 120, 121, 124, 128):
        fields = ",".join(f"a{i}" for i in range(width))
        values = ",".join(str(i) for i in range(width))
        for depth in (15, 16):
            path = "hop (" * depth + "t" + ")" * depth
            body = f"{{my ({fields}) = {path}; a0}}"
            yield f"limit-{width}-{depth}", f"our route t = {body}\nsay: route ({values})"

    # Insert a forwarding path at one chosen site, leaving the other
    # branches and competing demands untouched.
    scenarios = {
        "fork": [
            "our r t = {my p = @; (p.0,p.1,t.0)}\nsay: r (1,2)",
            "our r t = {my p = @; my (a,b)=p; my (x,y)=t; (a,y,x,b)}\nsay: r (true,7)",
            "our r t = {my p = @; my (a,b)=p; my (x,y,z)=t; (a,z)}\nsay: r (1,2)",
            "our r t = {my p = @; (p.0,p.2)}\nsay: r (1,2)",
            "our r t = {my p = @; my (a,b)=p; (a+1,if t.0: b else: a)}\nsay: r (3,4)",
            "our r t = {my p = @; (p.0+1,p.1+1.5)}\nsay: (r (1,2),r (1.5,3))",
            "our r t = {my p = @; case p: (a,b) -> (b,a)}\nsay: r (1,2)",
            "our r t = {my p = @; (p.0, p.1, p)}\nsay: r ((3,4),[5])",
            "our r t = {my p = @; my (a,b)=p; if a: p else: t}\nsay: r (false,4)",
            "our r t = {my p = @; (p.0+1,p.1+1.5)}\nour f x=r (x,x)\nsay: f 4",
        ],
        "join": [
            "our r t b = {my p=if b: @ else: (1,2); p.1}\nsay: r (3,4) false",
            "our r t b = {my p=if b: @ else: (1,2,3); p.0}\nsay: r (3,4) true",
            "our r t b = {my p=if b: @ else: 1; p.0}\nsay: r (3,4) false",
            "our r t b = {my p=choose b (1,2,3) (@); p.2}\nsay: r (3,4) true",
            "our r t b = if b: @ else: 1.25\nsay: (r 2 true,r (2,3) false)",
            "our r t b = if b: @ else: (1,2)\nsay: (r (2,3) true,r (1,2,3) false)",
            "our r t b = {my p=if b: @ else: (2.5,4); my (x,y)=p; (x+1,y+2)}\nsay: r (2,3) true",
            "our r t b = {my p=if b: @ else: (1,2); p.1}\nsay: r true true",
            "our r (t:any) b = if b: @ else: 2\nsay: r (1,2) true",
        ],
        "fields": [
            "our r t = {my p = @; (p.a,t.b)}\nsay: r {a:1,b:true}",
            "our r t = {my p = @; (p.a,t.b)}\nsay: r {a:1,}",
            "our r t = {my {a,b=9} = @; (a,b)}\nsay: (r {a:3,},r {a:1,b:2})",
            "our r t = {my p = @; my q={..p,b:3}; (p.a,q.b)}\nsay: r {a:1,b:2}",
            "our r t = {my p = @; my q={b:4,..p}; (p.b,q.b)}\nsay: r {a:1,b:true}",
            "our r t b = {my p=if b: @ else: {a:1,}; p.b}\nsay: r {a:4,b:3} true",
            "our r t b = {my p=if b: @ else: {a:1,}; p.a}\nsay: r {a:4,b:3} true",
            "struct xy {a:int,b:int}\nour r t = {my p = @; p.a}\nsay: r (xy {a:4,b:3})",
            "our r t = {my p = @; p.a.1}\nsay: r {a:(2,3),b:[0]}",
            "our r t = {my p = @; p.a 3}\nsay: r {a:(\\x -> x+1),}",
        ],
        "lists": [
            "our r t = {my xs = @; xs[0].1}\nsay: r [(2,4)]",
            "our r t = {my xs = @; xs[0].1}\nsay: r [true]",
            "our r t = {my xs = @; (xs[0], t[1])}\nsay: r [1,2]",
            "our r t = {my xs = @; xs + [3]}\nsay: r [1,2]",
            "our r t = {my xs = @; xs.map (\\p -> p.0)}\nsay: r [(1,2),(3,4)]",
            "our r t = {my xs = @; xs.map (\\p -> p.a)}\nsay: r [{a:2,},{a:3,b:4}]",
            "our r t = {my xs = @; (xs.map hop,t.map hop)}\nsay: r [(1,2)]",
            "our r t = {my xs = @; my ys:list int=xs; ys}\nsay: r [true]",
            "our r t = {my xs = @; my ys:array int=xs; ys}\nsay: r [3,4]",
            "our r (t:list int) = {my xs:array int = @; xs}\nsay: r [3,4]",
            "our r t = {my xs = @; my ys:list any=xs; ys}\nsay: r [(1,2),(3,4)]",
            "our r t = {my xs = @; xs.map (\\p -> (p,p))}\nsay: (r [],r [1],r [true])",
        ],
        "state": [
            "our r t = {my $p = @; &p[0]=(5,6); $p}\nsay: r [(1,2)]",
            "our r t = {my $p = @; &p[0]=true; $p}\nsay: r [(1,2)]",
            "our r t = {my $p = @; &p.v=[(5,6)]; $p.v}\nsay: r {v:[(1,2)],}",
            "our r t = {my $p = @; &p.v=[true]; $p.v}\nsay: r {v:[(1,2)],}",
            "our r t = {my $p = @; &p.v=2.5; ($p.v,t.v)}\nsay: r {v:1,}",
            "our r t = {my $p = @; &p += 2.5; ($p,t)}\nsay: r 1",
            "my $s=3\nmy t = $s\nmy x=@\n&s += 2\nsay: ($s,x,t)",
        ],
        "calls": [
            "our r t = {my p = @; p.0 p.1}\nsay: r ((\\x -> x+1),2)",
            "our r t = {my p = @; p.0 p.1}\nsay: r ((\\x -> x+1),true)",
            "our r t = {my p = @; p.0 p.1}\nsay: r ((\\x -> {say x; x}),2)",
            "our r t = {my g = @; (g 3,g 5)}\nsay: r (\\x -> {say x; x+2})",
            "our r t = {my g = @; g 2 3}\nsay: r first",
            "our r t = {my g = @; g 2}\nsay: r (first true)",
            "our f {x=4} y = x+y\nour r t = {my g = @; g(x=7,3)}\nsay: r f",
            "our f {x=4} y = x+y\nour r t = {my g = @; g(3)}\nsay: r f",
            "our r t = {my g = @; [1,2].map g}\nsay: r (\\i -> (i,i+1))",
            "our r t n = if n==0: @ else: r (hop t) (n-1)\nsay: r (7,8) 2",
        ],
        "effect": [
            "act ask:\n    our get: () -> int\nmy r(t: _ -> _) = catch ((@) 3): ask::get(), _ -> 7\nsay: catch (r (\\x -> ask::get())): ask::get(), k -> k 42",
            "act ask:\n    our get: () -> int\nmy r(t: _ -> [ask] _) = catch ((@) 3): ask::get(), _ -> 7\nsay: catch (r (\\x -> ask::get())): ask::get(), k -> k 42",
            "our log x={say x; x}\nour r t = first (@) (log 9)\nsay: r (1,2)",
            "our log x={say x; x}\nour r t = second (log 9) (@)\nsay: r (log 2)",
            "our r t = {my (a,b) = @; a b}\nsay: r ((\\x -> {say x; x}),4)",
        ],
        "origin": [
            "our bit (x:bool)=x\nour num (x:int)=x\nour r t = (bit (@),num t)\nsay: r 1.25",
            "our bit (x:bool)=x\nour num (x:int)=x\nour r t = (num t,bit (@))\nsay: r 1.25",
            "our bit (x:bool)=x\nour num (x:int)=x\nour r t = {my (a,b)=@; (bit a,num t.0,b)}\nsay: r (1.25,3)",
            "our r t = {my p = @; my x:int=p.1; if t.1: x else: p.0}\nsay: r (1,1.5)",
            "our r t = {my p = @; (p+1,p+1.25)}\nsay: (r 1,r 2.5)",
            "our r t = {my p = @; (p+1,p+1.25)}\nsay: r true",
            "our r t = {my p = @; (p+1,p+1.25)}\nsay: r (1,2)",
            "our r t = {my p = @; (p.0+1,p.1+1.5)}\nsay: (r (2,3),r (2.5,3),r (4,5))",
        ],
    }
    for kind, templates in scenarios.items():
        for i, text in enumerate(templates):
            assert text.count("@") == 1
            for k, rhs in enumerate(ROUTES):
                yield f"{kind}-{i:02}-{k}", text.replace("@", rhs.replace("@", "t"))

    # Literal producers are distinct from variables at a call boundary.
    # Empty lists, opaque joins and fixed lower bounds are observed early.
    for i, (source, use) in enumerate([
        ("[]", "my a:list int = p\nmy b:list bool = p\nsay: (a,b)"),
        ("[]", "say: (p + [1],p + [true])"),
        ("(1,2)", "my q=if true: p else: (3,4,5)\nsay: q.0"),
        ("1.25", "my q=if true: p else: (3,4)\nsay q"),
        ("1", "my x:bool=p\nsay x"),
        ("(1,2)", "my x:bool=p\nsay x"),
        ("[(1,2)]", "my $q=p\n&q[0]=(2,true)\nsay $q"),
        ("(1,2)", "my a=hop p\nmy b=hop a\nsay: (a.1,b.0)"),
        ("{say 5; (1,2)}", "say: p.1"),
    ]):
        for k, rhs in enumerate(ROUTES[:-1]):
            yield f"literal-{i:02}-{k}", f"my p={rhs.replace('@', source)}\n{use}"


if __name__ == "__main__":
    out = Path(sys.argv[1])
    out.mkdir(parents=True, exist_ok=True)
    seen = set()
    for name, body in cases():
        assert body not in seen, name
        seen.add(body)
        (out / f"obstacle-{name}.yu").write_text(HEADS + body + "\n", encoding="utf-8")
