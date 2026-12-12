import Fresh.EffectFromSolve

/-! For the closed, fully applied fragment, derive the runtime
    interpretation from the very same model as inference. -/
namespace Fresh.Effect.Branch.Regular.Nested.Args.Source
open Yulang
variable {k : Nat}

inductive Value where
  | num (i : Int)
  | bit (b : Bool)
  deriving DecidableEq, Repr

def Holds (le : Order k) (t : Ref k) : Value → Prop
  | .num _ => le int t
  | .bit _ => le bool t

structure Proper (le : Order k) : Prop where
  refl : ∀ t, le t t
  trans : ∀ {a b c}, le a b → le b c → le a c
  noInt : ¬ le bool int
  noBool : ¬ le int bool

theorem proper {S : Type} {ns : Nodes 0 k} {m : Graph 0 S} {v : Ref k → S}
    (r : RegularNestedModels.Realizes (layout ns) m Structural.rowLe v) :
    Proper (order m v) := by
  have i := r int (by intro h; cases h)
  have b := r bool (by intro h; cases h)
  refine ⟨fun _ => RegularValueTypes.node_subtype_refl _,
    fun x y => RegularValueTypes.node_subtype_trans x y,?_,?_⟩
  · intro h
    have bad := RegularValueTypes.subtype_trans b.2 (RegularValueTypes.subtype_trans h i.1)
    exact RegularValueTypes.distinct_bases_not_subtypes
      (left := .bool) (right := .int) (by decide) bad
  · intro h
    have bad := RegularValueTypes.subtype_trans i.2 (RegularValueTypes.subtype_trans h b.1)
    exact RegularValueTypes.distinct_bases_not_subtypes
      (left := .int) (right := .bool) (by decide) bad

variable {le : Order k}

theorem Proper.up (ok : Proper le) {a b v} (sub : le a b) (h : Holds le a v) :
    Holds le b v := by
  cases v <;> exact ok.trans h sub

theorem Proper.num (ok : Proper le) {t v} (sub : le t int) (h : Holds le t v) :
    ∃ i, v = .num i := by
  cases v with
  | num => exact ⟨_,rfl⟩
  | bit => exact False.elim (ok.noInt (ok.trans h sub))

theorem Proper.bit (ok : Proper le) {t v} (sub : le t bool) (h : Holds le t v) :
    ∃ b, v = .bit b := by
  cases v with
  | num => exact False.elim (ok.noBool (ok.trans h sub))
  | bit => exact ⟨_,rfl⟩

abbrev Store := Row Value
abbrev Valid (le : Order k) := Eval.Covers (Holds le)

def set (env : Store) (x : Nat) (v : Value) := overlay (single x v) env

theorem extend {Γ env x t v} (h : Valid le Γ env) (typed : Holds le t v) :
    Valid le (put Γ x t) (set env x v) := by
  intro i a b
  by_cases e : x = i
  · simp [put,set,overlay,single,e] at b ⊢
    exact b ▸ typed
  · simp [put,set,overlay,single,e] at b ⊢
    exact h _ _ b

end Fresh.Effect.Branch.Regular.Nested.Args.Source
