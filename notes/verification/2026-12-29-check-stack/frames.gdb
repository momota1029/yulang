set pagination off
set debuginfod enabled off
set auto-load off
set print demangle on
handle SIGSEGV stop print nopass
run
python
f=gdb.newest_frame()
while f:
    print(f"{f.level()} {hex(int(f.read_register('rsp')))} {f.name()}")
    f=f.older()
end
