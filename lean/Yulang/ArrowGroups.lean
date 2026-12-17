import Yulang.ArrowExecution
import Yulang.RecursiveJudgment

/-!
Recursive components with shared captures. Inside a component every
self-reference gets the same monotype. Outside, a single evaluated
object satisfies all simultaneous instances of the component. This is
the computation core after name and layout resolution. The typing rule
requires a pure right-hand side and covers even unguarded pure loops.
No productivity or termination conclusion is drawn.
-/
namespace Yulang.UnifiedInference.ArrowPackets

open InfiniteOperationalCorrespondence (CoreType CoreComp CoreBinding Model)
open InfiniteRowHygiene (emptyRow)
open OperationPackets (Interface Protocol Typing Related)
open RecursiveExecution (Ctx pureType inside tie expose combine)
open RecursiveJudgment (Offers offers_exists)
open Inference (Comp extend)

variable {n : Nat} {Key Atom α : Type}

def Family (M : Machine n Key Atom) (σ : Interface n Key Atom)
    (bs : List (CoreBinding n Key)) (rhs : Term n Key Atom) (t : CoreType n Key) :=
  Typing σ (.mono (pureType t) :: bs) (rhs.erase M.tag) (pureType t)

inductive Checks (M : Machine n Key Atom) (σ : Interface n Key Atom) :
    List (CoreBinding n Key) → Program n Key Atom → CoreComp n Key → Prop where
  | finish : Typing σ bs (e.erase M.tag) c → Checks M σ bs (.finish e) c
  | group :
      (∃ t, Family M σ bs rhs t) →
      Offers σ (Family M σ bs rhs) b →
      Checks M σ (b :: bs) tail c → Checks M σ bs (.group rhs tail) c

variable {M : Machine n Key Atom} {p : Protocol Key Atom α} {ctx : Ctx n Key α}
    {ρ : α → CoreComp n Key} {bs : List (CoreBinding n Key)} {σ : Interface n Key Atom}
    {env : List (Job n Key Atom)} {k : Nat}
    {rhs : Term n Key Atom} {c : CoreComp n Key} {a : CoreType n Key}

variable [DecidableEq Key]

def fixed (M : Machine n Key Atom) (p : Protocol Key Atom α) (ctx : Ctx n Key α)
    (rhs : Term n Key Atom) :=
  tie (infer M (p.rename some) (inside ctx) rhs)

def inferGroups (M : Machine n Key Atom) (p : Protocol Key Atom α) :
    Ctx n Key α → Program n Key Atom → RecursiveEffects.Scheme Key (Fin n) α
  | ctx, .finish e => infer M p ctx e
  | ctx, .group rhs tail =>
    let group := fixed M p ctx rhs
    combine group (inferGroups M p (expose group :: ctx) tail)

theorem fixed_iff (h : Related (p.eval ρ) ρ ctx bs) :
    Instance (fixed M p ctx rhs) ρ c ↔ Family M (p.eval ρ) bs rhs c.1 := by
  have inner : Related ((p.rename some).eval (extend (m := Model n Key) ρ c))
      (extend ρ c) (inside ctx) (.mono (pureType c.1) :: bs) := by
    rw [Protocol.lift]
    exact (h.lift c).mono (.pure (.var none))
  rw [fixed, RecursiveExecution.tie_exact, infer_iff M _ _ _ _ inner, Protocol.lift]
  rfl

private theorem extend_family {b : CoreBinding n Key}
    (h : Related (p.eval ρ) ρ ctx bs) (uses : Offers (p.eval ρ) (Family M (p.eval ρ) bs rhs) b) :
    Related (p.eval ρ) ρ (expose (fixed M p ctx rhs) :: ctx) (b :: bs) := by
  apply h.cons
  intro d
  have bridge := (RecursiveExecution.expose_exact (fixed M p ctx rhs) ρ d)
  have unfolding : Instance (expose (fixed M p ctx rhs)) ρ d ↔
      (expose (fixed M p ctx rhs)).Holds (Model n Key)
        (InfiniteOperationalCorrespondence.rowView n Key) (extend ρ d) := by unfold Instance; rfl
  refine unfolding.symm.trans (bridge.trans (Iff.trans ?_ (uses d).symm))
  constructor
  · rintro ⟨x,typed,le⟩
    exact ⟨x.1,(fixed_iff h).mp typed,le⟩
  · rintro ⟨t,typed,le⟩
    exact ⟨pureType t,(fixed_iff h).mpr typed,le⟩

/-- The static result covers failure at unused bindings. It requires
neither runtime values nor a finite representation of signed rows. -/
theorem groups_iff (h : Related (p.eval ρ) ρ ctx bs)
    (program : Program n Key Atom) :
    Instance (inferGroups M p ctx program) ρ c ↔ Checks M (p.eval ρ) bs program c := by
  induction program generalizing ctx bs with
  | finish e =>
    rw [inferGroups, infer_iff M p ctx e ρ h]
    exact ⟨Checks.finish,fun typed => by cases typed; assumption⟩
  | group rhs tail ih =>
    rw [inferGroups, RecursiveExecution.combine_exact]
    constructor
    · rintro ⟨⟨x,ok⟩,rest⟩
      have one : ∃ t, Family M (p.eval ρ) bs rhs t := ⟨x.1,(fixed_iff h).mp ok⟩
      obtain ⟨b,uses⟩ := offers_exists (p.eval ρ) one
      exact .group one uses ((ih (extend_family h uses)).mp rest)
    · intro typed
      cases typed with
      | group one uses rest =>
        obtain ⟨t,ht⟩ := one
        exact ⟨⟨pureType t,(fixed_iff h).mpr ht⟩,(ih (extend_family h uses)).mpr rest⟩


theorem unfold_safe (body : Family M σ bs rhs a) (supplied : Supplies M σ k bs env) :
    Safe M σ k (pureType a) (.fix rhs env) := by
  induction k with
  | zero => exact zero
  | succ k ih =>
    have smaller := supplied.shorten (Nat.le_succ k)
    exact (step rfl).mpr (term rhs body (smaller.mono (ih smaller)))

theorem Checks.safe {program : Program n Key Atom} (typed : Checks M σ bs program c)
    (supplied : Supplies M σ k bs env) : Safe M σ k c (.code program env) := by
  induction typed generalizing env k with
  | finish ok =>
    cases k with
    | zero => exact zero
    | succ k => exact (step rfl).mpr (term _ ok (supplied.shorten (Nat.le_succ k)))
  | group one uses _ ih =>
    cases k with
    | zero => exact zero
    | succ k =>
      have smaller := supplied.shorten (Nat.le_succ k)
      obtain ⟨t,ht⟩ := one
      apply (step rfl).mpr
      refine share (P := Family M σ _ _) ht (fun _ h => unfold_safe h smaller) ?_
      intro i hi v all
      apply ih
      apply (supplied.shorten (by omega)).cons
      intro c bind
      obtain ⟨u,hu,sub⟩ := (uses c).mp bind
      have atType : Safe M σ i (pureType u) (.value v) := Member.value (all u hu)
      exact atType.widen sub

theorem recursive (program : Program n Key Atom)
    (ok : Instance (inferGroups M p ctx program) ρ c)
    (inputs : EnvRel M p ctx ρ env) :
    Typed M (p.eval ρ) c (.code program env) := by
  obtain ⟨bs,related,supplied⟩ := inputs
  exact fun k => ((groups_iff related program).mp ok).safe (supplied k)

end Yulang.UnifiedInference.ArrowPackets
