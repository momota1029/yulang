import Yulang.I145BatchPrincipalC697

/-! Existing syntax for the exact arbitrary batch model, with one
immediate capture row, independent site requirements, and different
authored operation heads. The general proof quantifies over all finite
nonempty site lists, rather than installing a special both recognizer. -/
namespace Yulang.I145.C697.Batch

open Core.PresenceGeneration
open CommonEffectRequestGeneration (Computation)
open Yulang.I144
open Yulang.I143.C689.CapturedBatch (input key)
open Yulang.I142.C677 (Declarative)
open Yulang.I143.C679.LetEta (pure)
open Common (Row rowEmpty)
open Yulang.I145.C697.Emitter (namesDecode)
open Yulang.I145.C697.Arrow (fnValue)

inductive Slot where
  | cap
  | item (i : Nat)
  | ignored (i : Nat)
  deriving DecidableEq, Repr

abbrev Name := Named.Slot Slot

def liftSlot : Name → Name
  | .parameter (.item i) => .parameter (.item (i+1))
  | .parameter (.ignored i) => .parameter (.ignored (i+1))
  | k => k

def item : Name := .parameter (.item 0)
def ignored : Name := .parameter (.ignored 0)
def capture : Name := .parameter .cap

def ask : List Bool → TyTerm Name
  | [] => .top
  | _::as => .inter (.arrow (.base .unit) .empty (.var item) (.var item))
    ((ask as).rename liftSlot)

def produce : List Bool → TyTerm Name
  | [] => .base .unit
  | b::as =>
    let result := TyTerm.pair (.var item) (.base .unit)
    let eff := RowTerm.join (.join (.var capture) (.var item)) (.var (.operation (key b)))
    .pair (.arrow (.var ignored) (.var ignored) result eff) ((produce as).rename liftSlot)

def code (as : List Bool) : CompTerm Name :=
  .pure (.arrow (ask as) (.var capture) (produce as) .empty)

def dropSites : (as : List Bool) → {bs : List Bool} → Sites bs → Nat → Computation × Computation
  | _,_,.nil,_ => (unit,unit)
  | _,_,.cons a c _,0 => (a,c)
  | as,_,.cons _ _ d,i+1 => dropSites as d i

def fromSites (cap : Row) (d : Sites as) : Slot → Computation
  | .cap => (.base .unit,cap)
  | .item j => (dropSites [] d j).2
  | .ignored j => (dropSites [] d j).1

def codesAt (cap : Row) (d : Sites as) : Name → Computation :=
  Named.decode 1 (fromSites cap d)

theorem lift_assignment (cap : Row) (a c : Computation) (d : Sites bs) (b : Bool) :
    codesAt cap (@Sites.cons bs b a c d) ∘ liftSlot = codesAt cap d := by
  funext k; cases k with
  | operation d => rfl
  | parameter k => cases k <;> rfl

theorem ask_eval (cap : Row) (d : Sites as) :
    (ask as).eval Common.model (codesAt cap d) = requiresType d := by
  induction d with
  | nil => rfl
  | cons a c d ih =>
    simp only [ask,requiresType,TyTerm.eval,TyTerm.eval_rename,lift_assignment,ih]
    rfl

theorem produce_eval (cap : Row) (f : Computation) (d : Sites as) (fit : f.2 = cap) :
    (produce as).eval Common.model (codesAt cap d) = resultTy f d := by
  induction d with
  | nil => rfl
  | cons a c d ih =>
    simp only [produce,resultTy,TyTerm.eval,TyTerm.eval_rename]
    change Common.pair _ ((produce _).eval Common.model (codesAt cap (.cons a c d) ∘ liftSlot)) = _
    rw [lift_assignment,ih]
    congr 1
    change Common.arrow a.1 a.2 (Common.pair c.1 (.base .unit))
      (Common.rowJoin (Common.rowJoin cap c.2) _) =
        Common.arrow a.1 a.2 (Common.pair c.1 (.base .unit))
          (Common.rowJoin (Common.rowJoin f.2 c.2) _)
    rw [fit]
    rfl

theorem evaluated (cap : Row) (d : Sites as) :
    (code as).eval Common.model (codesAt cap d) = closureResult cap d := by
  change (Common.arrow ((ask as).eval Common.model (codesAt cap d)) cap
    ((produce as).eval Common.model (codesAt cap d)) rowEmpty,rowEmpty) = _
  rw [ask_eval,produce_eval cap ((requiresType d,cap) : Computation) d rfl]
  rfl

def rest (γ : Slot → Computation) : Slot → Computation
  | .cap => γ .cap
  | .item j => γ (.item (j+1))
  | .ignored j => γ (.ignored (j+1))

def sitesFrom : (as : List Bool) → (Slot → Computation) → Sites as
  | [],_ => .nil
  | _::bs,γ => .cons (γ (.ignored 0)) (γ (.item 0)) (sitesFrom bs (rest γ))


theorem lift_free (γ : Slot → Computation) :
    Named.decode 1 γ ∘ liftSlot = Named.decode 1 (rest γ) := by
  funext i
  cases i with
  | operation _ => rfl
  | parameter x => cases x <;> rfl

theorem ask_free (as : List Bool) (γ : Slot → Computation) :
    (ask as).eval Common.model (Named.decode 1 γ) = requiresType (sitesFrom as γ) := by
  induction as generalizing γ with
  | nil => rfl
  | cons a as ih =>
    simp only [ask,sitesFrom,requiresType,TyTerm.eval,TyTerm.eval_rename,lift_free,ih]
    rfl

theorem produce_free (as : List Bool) (γ : Slot → Computation) (f : Computation)
    (fit : f.2 = (γ .cap).2) :
    (produce as).eval Common.model (Named.decode 1 γ) = resultTy f (sitesFrom as γ) := by
  induction as generalizing γ with
  | nil => rfl
  | cons a as ih =>
    simp only [produce,sitesFrom,resultTy,TyTerm.eval,TyTerm.eval_rename,lift_free,
      ih (rest γ) fit]
    congr 1
    change Common.arrow (γ (.ignored 0)).1 (γ (.ignored 0)).2
      (Common.pair (γ (.item 0)).1 (.base .unit)) (Common.rowJoin
        (Common.rowJoin (γ .cap).2 (γ (.item 0)).2) (effect a)) =
      Common.arrow (γ (.ignored 0)).1 (γ (.ignored 0)).2
        (Common.pair (γ (.item 0)).1 (.base .unit))
        (Common.rowJoin (Common.rowJoin f.2 (γ (.item 0)).2) (effect a))
    rw [fit]

theorem model_code_eval (as : List Bool) (γ : Slot → Computation) :
    (code as).eval Common.model (Named.decode 1 γ) =
      closureResult (γ .cap).2 (sitesFrom as γ) := by
  let r : Row := (γ .cap).2
  let d := sitesFrom as γ
  change (Common.arrow ((ask as).eval Common.model (Named.decode 1 γ)) r
    ((produce as).eval Common.model (Named.decode 1 γ)) rowEmpty,rowEmpty) =
      closureResult r d
  rw [ask_free,produce_free as γ ((requiresType d,r) : Computation) rfl]
  rfl

def ReadModels (as : List Bool) (out : Computation) : Prop :=
  ∃ γ : Slot → Computation, Comp.le Common.model ((code as).eval Common.model (Named.decode 1 γ)) out

theorem exact_public_code (b : Bool) (bs : List Bool) (out : Computation) :
    Declarative (input (b::bs)) out ↔ ReadModels (b::bs) out := by
  rw [batch_models]
  constructor
  · rintro ⟨cap,d,yes⟩
    exact ⟨fromSites cap d,(evaluated cap d).symm ▸ yes⟩
  · rintro ⟨val,yes⟩
    exact ⟨_,_,(model_code_eval _ val) ▸ yes⟩

theorem compares_actual_both (out : Computation) :
    ReadModels [false,true] out ↔
      ∃ a ∈ (C691.run (C690.Controls.ground C690.Controls.both)).results, a.Up () out :=
  (exact_public_code false [true] out).symm.trans (C691.CapturedActual.actual_both_image out)

theorem compares_actual_principal_both :
    ∃ a ∈ (C691.run (C690.Controls.ground C690.Controls.both)).results,
      ∀ out, ReadModels [false,true] out ↔ a.Up () out := by
  obtain ⟨a,h,eq⟩ := C691.CapturedActual.actual_both_principal
  exact ⟨a,h,fun out => (exact_public_code false [true] out).symm.trans (eq out)⟩

#guard (Yulang.I145.C697.Surface.checked (code [false,true])).isSome

end Yulang.I145.C697.Batch
