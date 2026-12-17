import Yulang.ArrowCapture

/-!
Helpers are recursive programs in the inherited context. Each may use
the previous ones. Infer a pure family and retain a nonemptiness check
even if no method uses it. The returned value may contain arbitrary
higher-order operations on its latent rows. No helper value or chosen
type is an input to inference.
-/
namespace Yulang.UnifiedInference.ArrowPackets.Helpers

open OperationPackets (Interface Protocol Related)
open InfiniteOperationalCorrespondence (CoreComp CoreType CoreBinding Model rowView)
open RecursiveExecution (Ctx pureType expose tie)
open QualifiedJudgment (Bindings)
open RecursiveEffects (Formula Scheme)
open RecursiveJudgment (Offers offers_exists)
open Link (Jobs Inputs)
open Inference (extend)

variable {n : Nat} {Key Atom α : Type}

abbrev Programs (n : Nat) (Key Atom : Type) := List (Program n Key Atom)

def Family (M : Machine n Key Atom) (api : Interface n Key Atom)
    (bs : Bindings n Key) (h : Program n Key Atom) (t : CoreType n Key) :=
  Checks M api bs h (pureType t)

inductive Derives (M : Machine n Key Atom) (api : Interface n Key Atom) :
    Programs n Key Atom → Bindings n Key → Bindings n Key → Prop where
  | nil : Derives M api [] bs bs
  | cons :
      (∃ t, Family M api bs h t) →
      Offers api (Family M api bs h) b →
      Derives M api rest (b :: bs) final →
      Derives M api (h :: rest) bs final

def install : Programs n Key Atom → Jobs n Key Atom → Jobs n Key Atom
  | [], env => env
  | h :: hs, env => install hs (.code h env :: env)

structure Plan (n : Nat) (Key α : Type) where
  scope : Ctx n Key α
  required : Formula Key (Fin n) α

variable [DecidableEq Key]

def generalize (M : Machine n Key Atom) (p : Protocol Key Atom α)
    (ctx : Ctx n Key α) (h : Program n Key Atom) : Scheme Key (Fin n) α :=
  tie ((inferGroups M p ctx h).rename (Option.map some))

def generate (M : Machine n Key Atom) (p : Protocol Key Atom α) :
    Programs n Key Atom → Ctx n Key α → Plan n Key α
  | [], ctx => ⟨ctx,.top⟩
  | h :: hs, ctx =>
    let family := generalize M p ctx h
    let more := generate M p hs (expose family :: ctx)
    ⟨more.scope,.and (.existsSlot family) more.required⟩

variable {M : Machine n Key Atom} {api : Interface n Key Atom} {p : Protocol Key Atom α}
    {ctx : Ctx n Key α} {ρ : α → CoreComp n Key} {bs final : Bindings n Key}
    {env : Jobs n Key Atom} {h : Program n Key Atom} {hs : Programs n Key Atom}

private theorem family_iff (related : Related (p.eval ρ) ρ ctx bs) (c : CoreComp n Key) :
    Instance (generalize M p ctx h) ρ c ↔ Family M (p.eval ρ) bs h c.1 := by
  rw [generalize,RecursiveExecution.tie_exact,Family,← groups_iff related h]
  unfold Instance
  rw [Formula.holds_rename]
  have eq :
      extend (m := Model n Key) (extend ρ c) (pureType c.1) ∘ Option.map some =
        extend ρ (pureType c.1) := by
    funext i
    cases i <;> rfl
  rw [eq]

private theorem extended {b : CoreBinding n Key}
    (related : Related (p.eval ρ) ρ ctx bs)
    (uses : Offers (p.eval ρ) (Family M (p.eval ρ) bs h) b) :
    Related (p.eval ρ) ρ (expose (generalize M p ctx h) :: ctx) (b :: bs) := by
  apply related.cons
  intro c
  have bridge := RecursiveExecution.expose_exact (generalize M p ctx h) ρ c
  unfold Instance at bridge
  rw [bridge,uses c]
  constructor
  · rintro ⟨x,typed,le⟩
    exact ⟨_,(family_iff related x).mp (by unfold Instance; exact typed),le⟩
  · rintro ⟨t,typed,le⟩
    refine ⟨pureType t,?_,le⟩
    have result := (family_iff related (pureType t)).mpr typed
    unfold Instance at result
    exact result

theorem Derives.related (rule : Derives M (p.eval ρ) hs bs final)
    (given : Related (p.eval ρ) ρ ctx bs) :
    Related (p.eval ρ) ρ (generate M p hs ctx).scope final := by
  induction rule generalizing ctx with
  | nil => exact given
  | cons _ uses _ ih => exact ih (extended given uses)

theorem Derives.inputs (rule : Derives M api hs bs final) (given : Inputs M api bs env) :
    Inputs M api final (install hs env) := by
  induction rule generalizing env with
  | nil => exact given
  | cons _ uses _ ih =>
    apply ih
    intro k
    apply (given k).cons
    intro c use
    obtain ⟨_,checked,le⟩ := (uses c).mp use
    exact (Checks.safe checked (given k)).widen le

theorem generate_iff (given : Related (p.eval ρ) ρ ctx bs) :
    (generate M p hs ctx).required.Holds (Model n Key) (rowView n Key) ρ ↔
      ∃ final, Derives M (p.eval ρ) hs bs final := by
  induction hs generalizing ctx bs with
  | nil => exact ⟨fun _ => ⟨_,.nil⟩,fun _ => trivial⟩
  | cons h hs ih =>
    have atType (c : CoreComp n Key) :=
      family_iff (M := M) (h := h) given c
    unfold Instance at atType
    simp only [generate,Formula.Holds]
    constructor
    · rintro ⟨⟨c,typed⟩,more⟩
      have one : ∃ t, Family M (p.eval ρ) bs h t := ⟨c.1,(atType c).mp typed⟩
      obtain ⟨b,uses⟩ := offers_exists (p.eval ρ) one
      obtain ⟨final,result⟩ := (ih (extended given uses)).mp more
      exact ⟨final,.cons one uses result⟩
    · rintro ⟨final,rule⟩
      cases rule with
      | cons one uses rest =>
        obtain ⟨t,typed⟩ := one
        exact ⟨⟨pureType t,(atType (pureType t)).mpr typed⟩,(ih (extended given uses)).mpr ⟨_,rest⟩⟩

end Yulang.UnifiedInference.ArrowPackets.Helpers
