import Yulang.GeneralDeclarativeI65I74GeneralWhereSpan496

namespace Yulang.GeneralDeclarativeI65.I72.OpenTail414
open GeneralDeclarativeI65 (Origin)
open Checker408 (Problem)

structure OpenOriginPoint497 where
  index : Nat
  label : Nat
  field : Nat
  tail : Nat
  deriving DecidableEq

def openOriginPayload497 (o : Origin) : Option (Nat × Nat × Nat) :=
  match o.endpoint with
  | .ordinary (.record l (.var f) (.var t)) => some (l,f,t)
  | _ => none

theorem open_origin_payload_exact497 (o : Origin) (l f t : Nat) :
    openOriginPayload497 o = some (l,f,t) ↔ o.endpoint = openTerm l f t := by
  unfold openOriginPayload497
  split
  · rename_i a b c h
    simp [openTerm,h]
  · rename_i h
    constructor
    · intro no; contradiction
    · intro yes
      exact False.elim (h _ _ _ (by simpa [openTerm] using yes))

def readOpenOriginPoint497 (os : List Origin) (slot i : Nat) :
    Option OpenOriginPoint497 := do
  let o ← os[i]?
  if o.slot != slot then none else
    let (l,f,t) ← openOriginPayload497 o
    pure ⟨i,l,f,t⟩

def OriginalOriginPoint497 (os : List Origin) (slot : Nat) (r : OpenOriginPoint497) : Prop :=
  ∃ o, os[r.index]? = some o ∧ o.slot = slot ∧ o.endpoint = openTerm r.label r.field r.tail

theorem read_open_origin_point_exact497 (os : List Origin) (slot i : Nat) (r : OpenOriginPoint497) :
    readOpenOriginPoint497 os slot i = some r ↔ r.index = i ∧ OriginalOriginPoint497 os slot r := by
  constructor
  · intro ran
    cases atI : os[i]? with
    | none => simp [readOpenOriginPoint497,atI] at ran
    | some o =>
      by_cases hslot : o.slot = slot
      · cases decoded : openOriginPayload497 o with
        | none => simp [readOpenOriginPoint497,atI,hslot,decoded] at ran
        | some payload =>
          rcases payload with ⟨l,f,t⟩
          have same : ⟨i,l,f,t⟩ = r := by
            simpa [readOpenOriginPoint497,atI,hslot,decoded] using ran
          subst r
          exact ⟨rfl,o,atI,hslot,(open_origin_payload_exact497 ..).mp decoded⟩
      · simp [readOpenOriginPoint497,atI,hslot] at ran
  · rintro ⟨rfl,o,atI,hslot,raw⟩
    simp [readOpenOriginPoint497,atI,hslot,(open_origin_payload_exact497 ..).mpr raw]

def originalOriginPoints497 (os : List Origin) (slot : Nat) : List OpenOriginPoint497 :=
  (List.range os.length).filterMap (readOpenOriginPoint497 os slot)

theorem original_origin_points_are_exhaustive497 (os : List Origin) (slot : Nat)
    (r : OpenOriginPoint497) :
    r ∈ originalOriginPoints497 os slot ↔ OriginalOriginPoint497 os slot r := by
  simp only [originalOriginPoints497,List.mem_filterMap,read_open_origin_point_exact497,List.mem_range]
  constructor
  · rintro ⟨_,_,_,yes⟩
    exact yes
  · intro yes
    have within := (List.getElem?_eq_some_iff.mp yes.choose_spec.1).1
    exact ⟨r.index,within,rfl,yes⟩

end Yulang.GeneralDeclarativeI65.I72.OpenTail414
