import Std

/-!
# Demanding application syntax after constraint collection

An immutable syntax site in one driver determines an ordered operand
plan. Its next consumer may run with a different environment. The type
collector always runs. Only saving an extra copy for later consumers
depends on the mode. A use may itself require preparation.
-/
namespace Yulang.UnifiedInference.OperandDemand

variable {S P A : Type} [DecidableEq S]

inductive Event (S : Type) where
  | collect (x : S)
  | use (x : S)

def Event.site : Event S → S
  | .collect x | .use x => x

def Event.save (e : Event S) (eager : Bool) : Bool :=
  match e with
  | .collect _ => eager
  | .use _ => true

abbrev Memo (S P : Type) := S → Option P

variable (plan : S → P) (step : A → Event S → P → A)

def Valid (m : Memo S P) : Prop := ∀ i p, m i = some p → p = plan i

def store (m : Memo S P) (x : S) : Memo S P :=
  fun i => if i = x then some (plan x) else m i

theorem preserved (m : Memo S P) (x : S) (ok : Valid plan m) :
    Valid plan (store plan m x) := by
  intro i v h
  by_cases eq : i = x
  · subst i
    simpa [store, eq_comm] using h
  · exact ok i v (by simpa [store, eq] using h)

def run (eager : Bool) : List (Event S) → Memo S P → A → A
  | [], _, a => a
  | e :: es, m, a =>
    let p := (m e.site).getD (plan e.site)
    let m' := if e.save eager then store plan m e.site else m
    run eager es m' (step a e p)

theorem steps (eager : Bool) (es : List (Event S)) (m : Memo S P)
    (a : A) (ok : Valid plan m) :
    run plan step eager es m a = es.foldl (fun b e => step b e (plan e.site)) a := by
  induction es generalizing m a with
  | nil => rfl
  | cons e es ih =>
    have read : (m e.site).getD (plan e.site) = plan e.site := by
      cases h : m e.site with
      | none => rfl
      | some p => exact ok _ p h
    rw [run, read, List.foldl_cons]
    apply ih
    split
    · exact preserved plan m e.site ok
    · exact ok

theorem exact (es : List (Event S)) (a : A) :
    run plan step false es (fun _ => none) a =
    run plan step true es (fun _ => none) a := by
  have ok : Valid plan (fun _ => none) := by intro i p h; cases h
  rw [steps plan step _ _ _ _ ok, steps plan step _ _ _ _ ok]

/-- A local read of an inert value has no destination for dispatch
evidence. Lookup and application of the *representation* are outside
this step and occur on both sides. -/
theorem inert {V D : Type} (attach : V → D → V) (v : V)
    (h : ∀ d, attach v d = v) (choices : List D) :
    choices.foldl attach v = v := by
  induction choices with
  | nil => rfl
  | cons d ds ih => simpa [h] using ih

end Yulang.UnifiedInference.OperandDemand
