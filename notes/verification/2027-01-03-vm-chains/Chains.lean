/-! A prepared edge describes an Unless whose target selects a literal
    false on the same test. The next guard, if present, tests the destination
    immediately after this assignment. The tape and PCs are unchanged. -/
namespace ScriptChain

structure Edge where
  target : Nat
  dest : Nat

variable {Slots H C R : Type}
  (read : Slots → Nat → Option Bool)
  (handlers : Nat → H → Except H H) (choices : Nat → C → C)
  (fail resume : Nat → Slots → H → C → R)
  (writeFalse : Nat → Nat → Slots → H → C → Except R (Slots × C))
  (limit : Nat)

-- Publication can reject the write. An error carries the whole outcome
-- up to that point. Success includes the snapshot and the updated slots.
-- The prepared run still reads the entry guard, even on a resumed entry.
def run (prepared : Bool) (path : List Edge) (entry : Bool) (pc test : Nat)
    (s : Slots) (h : H) (c : C) : R :=
  match path with
  | [] => resume pc s h c
  | e :: rest =>
    if pc = limit then resume pc s h c else
    match (if prepared && !entry then some false else read s test) with
    | none => fail pc s h c
    | some true => resume (pc + 1) s h c
    | some false =>
      match handlers e.target h with
      | .error h' => fail pc s h' c
      | .ok h' =>
        let c' := choices e.target c
        if e.target = limit then resume e.target s h' c' else
        if limit < e.target then fail e.target s h' c' else
        match (if prepared then some false else read s test) with
        | none => fail e.target s h' c'
        | some true => resume e.target s h' c'
        | some false =>
          match writeFalse e.target e.dest s h' c' with
          | .error result => result
          | .ok (s', c'') => run prepared rest false (e.target + 1) e.dest s' h' c''

theorem chain_exact
    (stored : ∀ p i s h c s' c', writeFalse p i s h c = .ok (s', c') → read s' i = some false)
    (path : List Edge) (pc test : Nat) (s : Slots) (h : H) (c : C) :
    run read handlers choices fail resume writeFalse limit true path true pc test s h c =
    run read handlers choices fail resume writeFalse limit false path true pc test s h c := by
  suffices aux : ∀ entry, (entry = false → read s test = some false) →
      run read handlers choices fail resume writeFalse limit true path entry pc test s h c =
      run read handlers choices fail resume writeFalse limit false path entry pc test s h c from
    aux true (by simp)
  induction path generalizing pc test s h c with
  | nil => intros; rfl
  | cons e rest ih =>
    intro entry known
    have guard : (if true && !entry then some false else read s test) = read s test := by
      cases entry with
      | false => exact (known rfl).symm
      | true => rfl
    simp only [run, guard, Bool.false_and, Bool.false_eq_true, ite_false, ite_true]
    cases r : read s test with
    | none => rfl
    | some bit =>
      cases bit with
      | true => rfl
      | false =>
        cases handlers e.target h with
        | error => rfl
        | ok h' =>
          cases w : writeFalse e.target e.dest s h' (choices e.target c) with
          | error => simp only [w]
          | ok pair =>
            obtain ⟨s', c'⟩ := pair
            simp only [w, ih _ _ _ _ _ false (fun _ => stored _ _ _ _ _ _ _ w)]

#print axioms chain_exact
end ScriptChain
