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

// The first comparison fails. The standard condition handler must
// resume the suffix, including ask, to reach the second element.
export const guardSource = `act channel 'a:
    our ask: () -> 'a
our answer(a:[channel _] _) = catch a: channel::ask(),k -> answer(k 3)
our work ()=if any [2,3] == channel::ask():1 else:0
answer(work())`;

export function guardTypes(current) {
    return current ? [
        ["answer", "'a [channel int, 'r] -> ['r] 'a"],
        ["work", "() -> [channel('a & float)] int"],
    ] : [
        ["answer", "'a [channel(int | 'b); 'c] -> ['c] 'a"],
        ["work", "() -> [channel 'a, junction] int where Eq('a | int)"],
    ];
}

export function guardCase() {
    const edits = [10, 11, 12, 13, 14].map(n => [guardSource.replace("k 3", "k " + n), "0"]);
    return {label: "guard-replay", source: guardSource, expected: "1", edits};
}
