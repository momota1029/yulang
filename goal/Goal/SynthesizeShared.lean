import Goal.SharedRecordCertificate

set_option warningAsError true
set_option autoImplicit false

namespace Yulang.Goal.SynthesizeShared

open SharedGroundModel SharedRecordCertificate

mutual
  /-- Fail on any reference to the slot being defined or to a later slot. -/
  def restrict {n : Nat} (cut : Nat) : {p : Polarity} → Ty (Fin n) p → Option (Ty (Fin cut) p)
    | _,.param i => if older : i.val<cut then some (.param ⟨i.val,older⟩) else none
    | _,.int => some .int
    | _,.bool => some .bool
    | _,.unit => some .unit
    | _,.never => some .never
    | _,.any => some .any
    | _,.nominal family => some (.nominal family)
    | _,.arrow a b => do
      let x ← restrict cut a
      let y ← restrict cut b
      some (.arrow x y)
    | _,.union a b => do
      let l ← restrict cut a
      let r ← restrict cut b
      some (.union l r)
    | _,.inter a b => do
      let l ← restrict cut a
      let r ← restrict cut b
      some (.inter l r)
    | _,.record fs => (restrictFields cut fs).map Ty.record
  termination_by structural _ t => t

  def restrictFields {n : Nat} (cut : Nat) :
      {p : Polarity} → RecordTy (Fin n) p → Option (RecordTy (Fin cut) p)
    | _,.nil => some .nil
    | _,.cons label value tail => do
      let here ← restrict cut value
      let next ← restrictFields cut tail
      some (.cons label here next)
  termination_by structural _ fs => fs
end

def definitionHint {n : Nat} (slot : Nat) : Bound (Fin n) → Option (Ty (Fin slot) .producer)
  | .subtype (.param point) target =>
    if point.val=slot then restrict slot target else none
  | _ => none

private def hasReverse {n : Nat} (bounds : List (Bound (Fin n)))
    (slot : Fin n) (target : Ty (Fin n) .producer) : Bool :=
  bounds.any fun edge =>
    match edge with
    | .subtype left (.param right) => decide (left=target ∧ right=slot)
    | _ => false

private def equalityHint {n : Nat} (bounds : List (Bound (Fin n))) (slot : Nat) :
    Bound (Fin n) → Option (Ty (Fin slot) .producer)
  | .subtype (.param point) target =>
    if point.val=slot && hasReverse bounds point target then restrict slot target else none
  | _ => none

/-- Prefer explicitly paired directions over one-sided upper shapes.
A chosen definition is only a guess. All original bounds are checked
by a separate verifier before a model is accepted. -/
def build (s : Scheme) : (count : Nat) → Table count
  | 0 => .empty
  | slot+1 =>
    let chosen := ((s.bounds.findSome? (equalityHint s.bounds slot)).orElse
      (fun _ => s.bounds.findSome? (definitionHint slot))).getD .any
    .extend (build s slot) (fun
      | .producer => chosen
      | .demand => .never)

def solve (s : Scheme) (fuel : Nat) : Option (Table s.parameters) :=
  let candidate := build s s.parameters
  if certifyWidth s candidate fuel then some candidate else none

theorem returns_verified (s : Scheme) (fuel : Nat) (answer : Table s.parameters)
    (good : solve s fuel = some answer) : TypeRelabel.Model s (expand answer) := by
  unfold solve at good
  dsimp only at good
  split at good
  · rename_i h
    have same := Option.some.inj good
    exact (congrArg (fun t => TypeRelabel.Model s (expand t)) same).mp
      (width_certificate_sound s _ _ h)
  · contradiction

theorem inhabited_if_solved (s : Scheme) (fuel : Nat) (answer : Table s.parameters)
    (good : solve s fuel = some answer) : ∃ u, s.Instance u := by
  have valid := returns_verified s fuel answer good
  refine ⟨s.body.subst (expand answer),expand answer,valid.1,?_,rfl⟩
  intro bound used
  cases bound <;> exact valid.2 _ used

theorem has_no_forward_shortcut (n : Nat) :
    (restrict n (Ty.param (Fin.last n) (p := .producer))).isNone = true := by
  simp [restrict]

-- The witness/safety check runs on the shared definitions, not the
-- exponentially large trees. The second test requires actual width
-- subtyping rather than merely syntactic root equality.
#guard (solve (DuplicationBudget.binaryScheme 72) 1).isSome
#guard (solve (widthExample 71) 2).isSome

def inconsistent : Scheme := ⟨1,[.subtype (.param 0) .unit,.subtype .bool (.param 0)],.param 0⟩
#guard (solve inconsistent 4).isNone

#print axioms returns_verified
#print axioms inhabited_if_solved
#print axioms has_no_forward_shortcut
end Yulang.Goal.SynthesizeShared
