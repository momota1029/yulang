// Exactly one request per choice. Neither latent response is fixed by
// the later calls to inner.
export const choiceSource = `act channel 'a:
    our ask: () -> 'a
our inner(a:[channel _] _) = catch a: channel::ask(),k -> k 7
our work b = if b: channel::ask() else: channel::ask()
(inner (work true),inner (work false))`;

export function choiceTypes(current) {
    const inner = current ? "'a ['r[channel int]] -> ['r] 'a" : "'a ['b & [channel(int | 'c); 'b]] -> ['b] 'a";
    return [["inner", inner], ["work", "bool -> [channel 'a] 'a"]];
}

export function multiplicityCase() {
    const edits = [10, 11, 12, 13, 14].map(n => [choiceSource.replace("k 7", "k " + n), `(${n}, ${n})`]);
    return {label: "multiplicity", source: choiceSource, expected: "(7, 7)", edits};
}
