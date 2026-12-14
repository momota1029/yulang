// Two independent instantiations of one operation in the same action.
// Keep compatibility checks and timing on exactly the same program.
export const localEchoSource = `act relay:
    our echo: 'a -> 'a
our branch(a:[relay] list int) = catch a: relay::echo x,k -> branch (k x) + branch (k x)
our send x = relay::echo x
our work n = {my a:int=send n; my b:str=send "ok"; if b=="ok": [a] else: [0]}
our run n=branch(work n)
run 7`;

export function localEchoTypes(current) {
    const branch = current ? "list int [relay, 'r] -> ['r] list int" : "list int [relay; 'a] -> ['a] list int";
    return [["branch", branch], ["send", "'a -> [relay] 'a"],
        ["work", "int -> [relay] list int"], ["run", "int -> list int"]];
}
