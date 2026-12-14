// Resume the same continuation with the updated and original states.
export const familySource = `act state 'a:
    our put: 'a -> ()
    our get: () -> 'a
our h n (a:[state _] _) = catch a:
    state::put v,k -> h v (k()) + h n (k())
    state::get(),k -> h n (k n)
our put x = state::put x
our get () = state::get()
our work x = {put x; [get()]}
our run n x = h n (work x)
run 2 7`;

export function familyTypes(current) {
    const h = current ? "'a -> 'b [state('a | 'c), 'r] -> ['r] 'b where 'b: Add"
        : "'a -> 'b [state('c & 'a); 'd] -> ['d] 'b | 'e where Add('e & 'b)";
    const work = current ? "'a -> [state('a | 'b)] list 'b" : "('a & 'b) -> [state('a & 'b)] list('b | 'a)";
    const run = current ? "'a -> 'b -> list ('a | 'b)" : "any -> 'a -> 'b | list 'a where 'b: Add";
    return [["h", h], ["put", "'a -> [state 'a] ()"], ["get", "() -> [state 'a] 'a"], ["work", work], ["run", run]];
}
