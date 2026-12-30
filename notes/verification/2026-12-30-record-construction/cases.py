"""Exercise record argument order, casts and saturation across both compilers."""
from pathlib import Path
import sys

def generate(folder):
    folder.mkdir()
    def write(name, text):
        (folder/(name+".yu")).write_text(text+"\n")

    common="struct row {left:int, right:float}\n"
    for name, args in (
        ("direct","left:{say 1; 7},right:{say 2; 11}"),
        ("swapped","right:{say 3; 11},left:{say 4; 7}"),
        ("extra","left:7,right:11,unused:{say 5; 0}"),
        ("shared","left:base,right:base"),
        ("spread","..pair"),
        ("partial","left:7,..rest"),
    ):
        write(name,common+"""my base = 9
my pair = {left:7,right:11}
my rest = {right:11,}
my x = row {"""+args+"""}
say (x.left,x.right)""")
    write("two-sites",common+"""my build n = row {left:n,right:n+1}
my x = build 10
my y = row {left:x.left+3,right:x.right+4}
say (x.left,x.right,y.left,y.right)""")
    write("nested",common+"""struct tree {a:row,b:row}
my t = tree {a:row {left:{say 1; 4},right:{say 2; 5}},b:row {left:{say 3; 6},right:{say 4; 7}}}
say (t.a.left,t.b.right)""")
    write("job","""act ask:
    our get: () -> int
struct task {key:int, job: () -> [ask] float}
my job () = ask::get()
my f (t:task) = catch t.job():
    ask::get(), k -> {say(k t.key); k (t.key+1)}
say: catch f (task {key:7,job:job}):
    ask::get(), k -> k 3""")
    write("stopped",common+"""my x = row {left:builtin::abort "first",right:builtin::abort "second"}
say x.left""")
    for count in [1,2,3,4,8,10,16,31,32,33,63,64,65,81]:
        fields=",".join(f"x{i}:int" for i in range(count))
        keys=list(range(count))
        for order,indices in [("forward",keys),("back",keys[::-1])]:
            supplied=",".join(f"x{i}:n+{i}" for i in indices)
            write(f"size-{count:02d}-{order}","struct slots {"+fields+"}\nmy make n = slots {"+supplied+"}\nmy data = make 5\nsay (data.x0,data.x"+str(count//2)+",data.x"+str(count-1)+")")
if __name__=="__main__":
    generate(Path(sys.argv[1]))
