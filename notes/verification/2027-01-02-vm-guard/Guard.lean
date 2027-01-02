/-! Reuse a guard bit for the immediate successor only. The handler and
    choice jumps can change control state but have no access to the slots.
    The visible tape maps a PC to a test only for a conditional assignment. -/
namespace ScriptGuard

variable {Slots H C R : Type}
  (read : Slots → Nat → Option Bool) (testAt : Nat → Option Nat)
  (handlers : Nat → H → Except H H) (choices : Nat → C → C)
  (fail resume : Nat → Slots → H → C → R)
  (write : Nat → Slots → H → C → Bool → R)

-- write includes validation of the selected source, publication (possibly
-- rejected), snapshots, the actual write and the remaining computation.
def dispatch (pc : Nat) (s : Slots) (h : H) (c : C) : R :=
  match testAt pc with
  | none => resume pc s h c
  | some i =>
    match read s i with
    | none => fail pc s h c
    | some bit => write pc s h c bit

-- Any subset of edges can be optimized, including just the taken edges.
-- On a miss the same PC still belongs to the ordinary dispatcher.
def guard (useBit : Nat → Bool → Bool) (pc test target : Nat)
    (s : Slots) (h : H) (c : C) : R :=
  let next := fun (to : Nat) (bit : Bool) (h' : H) (c' : C) =>
    if useBit to bit && testAt to == some test then write to s h' c' bit
    else dispatch read testAt fail resume write to s h' c'
  match read s test with
  | none => fail pc s h c
  | some true => next (pc + 1) true h c
  | some false =>
    match handlers target h with
    | .error h' => fail pc s h' c
    | .ok h' => next target false h' (choices target c)

-- A continuation is arbitrary, so another guard can follow a successful
-- write. It must make its own decision using the then-current slots.
theorem guard_exact (useBit : Nat → Bool → Bool) (pc test target : Nat)
    (s : Slots) (h : H) (c : C) :
    guard read testAt handlers choices fail resume write useBit pc test target s h c =
    guard read testAt handlers choices fail resume write (fun _ _ => false) pc test target s h c := by
  have next (to : Nat) (bit : Bool) (h' : H) (c' : C) (r : read s test = some bit) :
      (if useBit to bit && testAt to == some test then write to s h' c' bit
       else dispatch read testAt fail resume write to s h' c') =
        dispatch read testAt fail resume write to s h' c' := by
    split
    · rename_i hit
      have eq := (Bool.and_eq_true _ _ |>.mp hit).2
      simp [dispatch, eq_of_beq eq, r]
    · rfl
  unfold guard
  cases r : read s test with
  | none => rfl
  | some bit =>
    cases bit with
    | true => simpa using next (pc + 1) true h c r
    | false =>
      cases handlers target h with
      | error => rfl
      | ok h' => simpa using next target false h' (choices target c) r

#print axioms guard_exact
end ScriptGuard
