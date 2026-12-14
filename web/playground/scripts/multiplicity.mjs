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

// The choice handler explicitly reinstalls itself on each shot.
// Both resumes perform the external request in the suffix.
export const shotsSource = `act channel 'a:
    our ask: () -> 'a
act choice:
    our pick: () -> bool
my handle (a:[choice] _) = catch a: choice::pick(),k -> handle (k true) + handle (k false)
our work ()=handle({my b=choice::pick();my n=channel::ask(); n})
my outer(a:[channel _] _) = catch a: channel::ask(),k -> outer(k 7)
outer(work())`;

export function shotsTypes(current) {
    return [["work", current ? "() -> [channel 'a] 'a where 'a: Add"
        : "() -> [channel('b & 'a)] 'a | 'b where Add('b | 'a)"]];
}

export function shotsCase() {
    const edits = [10, 11, 12, 13, 14].map(n => [shotsSource.replace("k 7", "k " + n), String(2*n)]);
    return {label: "user-shots", source: shotsSource, expected: "14", edits};
}

// Each pick enters the arm once. Two resumptions of the first
// continuation each reach the second pick, producing three reads.
export const armSource = `act channel 'a:
    our ask: () -> 'a
act choice:
    our pick: () -> bool
my handle (a:[choice] _) = catch a: choice::pick(),k -> {my y:int=channel::ask();y + handle(k true) + handle(k false)}
our work ()=handle({my x=choice::pick();my z=choice::pick();1})
my outer(a:[channel _] _) = catch a: channel::ask(),k -> outer(k 7)
outer(work())`;

export function armTypes(current) {
    return [["work", current ? "() -> [channel('a & int)] int"
        : "() -> [channel('b & 'a & int)] 'a | 'b | int where Add('b | int | 'a)"]];
}

export function armCase() {
    const edits = [10, 11, 12, 13, 14].map(n => [armSource.replace("k 7", "k " + n), String(3*n+4)]);
    return {label: "arm-body", source: armSource, expected: "25", edits};
}

// 7 selects the guarded arm. Each other reply reaches the second
// clause, which reads the channel once more and returns its reply.
export const armGuardSource = `act channel 'a:
    our ask: () -> 'a
my outer(a:[channel _] _) = catch a: channel::ask(),k -> outer(k 7)
act choice:
    our pick: () -> bool
my handle(a:[choice] _)=catch a:
    choice::pick(),k if {my x:int=channel::ask();x == 7} -> k false
    choice::pick(),k -> {my y:int=channel::ask();y}
our work ()=handle({my b=choice::pick();1})
outer(work())`;

export function armGuardTypes(current) {
    return [["work", current ? "() -> [channel('a | 'b & int), choice] int"
        : "() -> [channel('a & int), choice] 'a | int where Eq('a | int)"]];
}

export const junctionGuardSource = `act ask:
    our get: () -> int
our f ()=catch ask::get():
    ask::get(),k if any [false,true] -> k 1
    ask::get(),k -> k 2
f()`;
export const junctionGuardTypes = [["f", "() -> [ask] int"]];

export function armGuardCase(junction) {
    if (junction) {
        const edits = [[true], [false], [true,false], [false,false], [false,true,true]].map(bs =>
            [junctionGuardSource.replace("[false,true]", JSON.stringify(bs)), bs.some(Boolean) ? "1" : "2"]);
        return {label: "arm-junction", source: junctionGuardSource, expected: "1", edits};
    }
    const edits = [10, 7, 12, 7, 14].map(n => [armGuardSource.replace("k 7", "k " + n), n === 7 ? "1" : String(n)]);
    return {label: "arm-guard", source: armGuardSource, expected: "1", edits};
}
