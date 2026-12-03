import Yulang.GeneralDeclarativeI65I74SurfaceA2S4Run601

/-! A second source entry actually runs §10.21 for each written field,
packs the solver templates, and assembles one shared nominal valuation.
Correctness below is joint over all source coordinates, not a collection
of independently satisfiable output instances. -/
namespace Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.S4
open SurfaceA2Goal594
open SurfaceA1Goal570 (RecBinder key labelKey listKey returned rhsType receiverType itemType)
open CommonNominalFullCarrier (nominal Ty Equivalent Subtype subtype_trans)
open GeneralNominalCommonBridge (Assignment)
open GeneralNominalCenteredHeadMatPatternSemantics (eqv_refl eqv_trans eqv_symm record_congr)
open GeneralNominalCenteredHeadMatCompilerSemantics (nominal_congr)

structure SolvedRow where
  owner : Nat
  binder : RecBinder
  value : Ty

def solveRoster (s : Scheme) (p : Assignment) :
    List (Nat × RecBinder) → Option (List SolvedRow)
  | [] => some []
  | (i,r)::xs => do
    let t ← runFieldReturn s i r (p (returned i)).1
    let tail ← solveRoster s p xs
    return ⟨i,r,t⟩ :: tail

def lookupSolved (xs : List SolvedRow) (i : Nat) : Option SolvedRow :=
  xs.find? fun row => row.owner == i

def realSolvedItem (roster : List SolvedRow) : ItemOrigin → Option Ty
  | .named i _ _ => some (nominal (key i) [])
  | .recursive i _ => (lookupSolved roster i).map SolvedRow.value

def solvedValue (s : Scheme) (roster : List SolvedRow) (p : Assignment) (t : Ty)
    (n : Nat) : Ty :=
  let q := s.originalPrefix.callOwner
  if n = receiverType q then nominal listKey [.inl t]
  else if n = itemType q then t
  else match lookupSolved roster (n/4) with
    | none => (p n).1
    | some r =>
      if n % 4 == 0 then r.value
      else if n % 4 == 1 then CommonNominalFullCarrier.record (labelKey r.binder.field) r.value .emptyRecord
      else (p n).1

def solveAssignment (s : Scheme) (p : Assignment) : Option Assignment := do
  let roster ← solveRoster s p s.recs
  let t ← realSolvedItem roster s.item
  return fun n => (solvedValue s roster p t n,(p n).2)

def solveOriginal (b : ByteArray) (q : Nat) (p : Assignment) : Option Assignment := do
  let s ← lowerOriginal b q
  solveAssignment s p

private inductive RowsAgree (p : Assignment) : List (Nat × RecBinder) → List SolvedRow → Prop
  | nil : RowsAgree p [] []
  | cons (exactValue : Equivalent t (returnAt p i r)) (tail : RowsAgree p xs ys) :
      RowsAgree p ((i,r)::xs) (⟨i,r,t⟩::ys)

private theorem solveRoster_builds_aligned_values {f : File} {q : Nat} {c : Call}
    {s : Scheme} (pre : S2.ExactPrefix f q c s.originalPrefix)
    (choice : ExactItemRead f q c s.item) (p : Assignment) (xs : List (Nat × RecBinder))
    (all : ∀ i r, (i,r) ∈ xs → OriginRec f i r) :
    ∃ ys, solveRoster s p xs = some ys ∧ RowsAgree p xs ys := by
  induction xs with
  | nil => exact ⟨[],rfl,.nil⟩
  | cons head rest ih =>
    rcases head with ⟨i,r⟩
    obtain ⟨val,solved,equiv⟩ := every_written_recursive_row_runs_the_actual_solver_recipe
      pre choice (all i r (by simp)) (p (returned i)).1
    obtain ⟨ys,got,aligned⟩ := ih (fun j r m => all j r (by simp [m]))
    exact ⟨⟨i,r,val⟩::ys,by simp [solveRoster,solved,got],.cons equiv aligned⟩

private inductive LookupAgree (p : Assignment) : Option (Nat × RecBinder) → Option SolvedRow → Prop
  | none : LookupAgree p none none
  | some (exactValue : Equivalent t (returnAt p i r)) :
      LookupAgree p (some (i,r)) (some ⟨i,r,t⟩)

private theorem lookup_agrees {p : Assignment} {xs : List (Nat × RecBinder)} {ys : List SolvedRow}
    (aligned : RowsAgree p xs ys) (k : Nat) :
    LookupAgree p (xs.find? fun ir => ir.1 == k) (lookupSolved ys k) := by
  induction aligned with
  | nil => exact .none
  | @cons val i r xs ys e tail ih =>
    by_cases hit : i = k
    · have h : LookupAgree p (some (i,r)) (some ⟨i,r,val⟩) := .some e
      simpa [lookupSolved,List.find?_cons,hit] using h
    · simpa [lookupSolved,List.find?_cons,hit] using ih

private theorem solved_item_agrees {f : File} {q : Nat} {c : Call} {s : Scheme}
    (roster : ∀ i r, (i,r) ∈ s.recs ↔ OriginRec f i r)
    (choice : ExactItemRead f q c s.item) {p : Assignment} {ys : List SolvedRow}
    (agree : RowsAgree p s.recs ys) :
    ∃ t, realSolvedItem ys s.item = some t ∧ Equivalent t (itemAt p s.item) := by
  cases ci : s.item with
  | named i n t =>
    exact ⟨_,rfl,eqv_refl _⟩
  | recursive i r =>
    rw [ci] at choice
    have lookup := lookup_agrees agree i
    rw [roster_lookup_finds_the_own_binder roster choice.1] at lookup
    cases hit : lookupSolved ys i with
    | none => rw [hit] at lookup; cases lookup
    | some t =>
      rw [hit] at lookup
      cases lookup with
      | some e => exact ⟨_,by simp [realSolvedItem,hit],e⟩

private theorem solved_value_agrees (s : Scheme) {p : Assignment} {ys : List SolvedRow}
    (aligned : RowsAgree p s.recs ys) {t : Ty} (itemEq : Equivalent t (itemAt p s.item))
    (n : Nat) :
    Equivalent (solvedValue s ys p t n) (instantiateValue s p n) := by
  by_cases receiver : n = receiverType s.originalPrefix.callOwner
  · have eq := nominal_congr listKey (.cons itemEq .nil)
    simpa [solvedValue,instantiateValue,receiver] using eq
  by_cases item : n = itemType s.originalPrefix.callOwner
  · subst n
    simpa [solvedValue,instantiateValue,receiver] using itemEq
  have link := lookup_agrees aligned (n/4)
  cases h₁ : s.recs.find? (fun ir => ir.1 == n/4) with
  | none =>
    rw [h₁] at link
    cases h₂ : lookupSolved ys (n/4) with
    | none => simp [solvedValue,instantiateValue,receiver,item,h₁,h₂]; exact eqv_refl _
    | some y => rw [h₂] at link; cases link
  | some y =>
    rcases y with ⟨i,r⟩
    rw [h₁] at link
    cases h₂ : lookupSolved ys (n/4) with
    | none => rw [h₂] at link; cases link
    | some t =>
      rw [h₂] at link
      cases link with
      | some e =>
        by_cases modulo : n % 4 = 0
        · simpa [solvedValue,instantiateValue,receiver,item,h₁,h₂,modulo] using e
        · by_cases modOne : n % 4 = 1
          · have prop := record_congr (labelKey r.field) e (eqv_refl .emptyRecord)
            simpa [solvedValue,instantiateValue,receiver,item,h₁,h₂,modulo,modOne] using prop
          · simp [solvedValue,instantiateValue,receiver,item,h₁,h₂,modulo,modOne]
            exact eqv_refl _

theorem actual_solver_produces_an_entire_correlated_nominal_model
    {f : File} {q : Nat} {c : Call} {s : Scheme} (data : ExactScheme f q c s)
    (param : Assignment) :
    ∃ m, solveAssignment s param = some m ∧ JointSame m (instantiate s param) ∧
      GeneralDeclarativeHead320.Models (raw s) m := by
  obtain ⟨ys,got,aligned⟩ := solveRoster_builds_aligned_values data.prefixExact data.itemExact
    param s.recs (fun i r m => (data.recsExact i r).mp m)
  obtain ⟨t,itemRead,e⟩ := solved_item_agrees data.recsExact data.itemExact aligned
  let m : Assignment := fun n => (solvedValue s ys param t n,(param n).2)
  have same : JointSame m (instantiate s param) :=
    fun n => ⟨solved_value_agrees s aligned e n,rfl⟩
  exact ⟨m,by simp [solveAssignment,got,itemRead,m],same,
    (the_whole_scheme_image_is_exact_with_no_residual_constraint data m).mpr
      ⟨param,fun n => ⟨eqv_symm (same n).1,(same n).2.symm⟩⟩⟩

theorem actual_original_solver_is_sound_and_jointly_principal
    {b : ByteArray} {f : File} {q : Nat} {c : Call}
    (auth : S1.File596.AuthoredFile b f) (call : CallAt f q c) :
    ∃ s, lowerOriginal b q = some s ∧
      (∀ param, ∃ m, solveOriginal b q param = some m ∧ GeneralDeclarativeHead320.Models (raw s) m) ∧
      (∀ m, GeneralDeclarativeHead320.Models (raw s) m →
        ∃ m', solveOriginal b q m = some m' ∧ JointSame m' m) ∧
      ∃ least, solveOriginal b q bottomParams = some least ∧
        Equivalent (least (itemType q)).1 (leastItem s.item) ∧
        ∀ m, GeneralDeclarativeHead320.Models (raw s) m →
          Subtype (least (itemType q)).1 (m (itemType q)).1 := by
  obtain ⟨s,got,data⟩ := unchanged_scoped_S4_correlated_scheme_holds b f q c auth call
  refine ⟨s,got,?_,?_,?_⟩
  · intro p
    obtain ⟨m,ran,_,fit⟩ := actual_solver_produces_an_entire_correlated_nominal_model data p
    exact ⟨m,by simp [solveOriginal,got,ran],fit⟩
  · intro m fit
    obtain ⟨m',ran,same,_⟩ := actual_solver_produces_an_entire_correlated_nominal_model data m
    exact ⟨m',by simp [solveOriginal,got,ran],fun n =>
      ⟨eqv_trans (same n).1 (data.retraction m fit n).1,
        (same n).2.trans (data.retraction m fit n).2⟩⟩
  · obtain ⟨least,ran,same,_⟩ := actual_solver_produces_an_entire_correlated_nominal_model data bottomParams
    refine ⟨least,by simp [solveOriginal,got,ran],eqv_trans (same (itemType q)).1 data.canonical,?_⟩
    exact fun m fit => subtype_trans (same (itemType q)).1.1 (data.least m fit)

end Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.S4
