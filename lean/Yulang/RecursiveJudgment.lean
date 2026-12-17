import Yulang.RecursiveExecution
import Yulang.RecursiveJudgmentFields

/-! A static judgment for recursive components with operation packets.

A component is typed after lexical placement and the supplied layout
conversion. The body sees one monomorphic self. The continuation may
instantiate the entire family of solutions independently at every use,
with the same outer bindings and packet interface throughout.

`inferUsing_iff` includes elaboration failure. It needs agreement of
the two static descriptions of the outer context. It does not require
a runtime environment, a terminating program or a successful solver.
The correctness of the supplied conversion is a separate question. -/
namespace Yulang.UnifiedInference.RecursiveJudgment

open RecursiveExecution
open InfiniteOperationalCorrespondence (CoreType CoreComp Model CoreBinding rowView)
open OperationPackets (Interface Protocol Related BlockTyping)
open FieldInference (Layout Term)
open Inference (Comp extend)

variable {n : Nat} {Key Atom α : Type}

/-- The recursive binder may denote a single function or a product
of functions, including nested records. -/
inductive RecursiveValue : Term n Key Atom → Prop where
  | lam {a body} : RecursiveValue (.lam a body)
  | pair {x y} : RecursiveValue x → RecursiveValue y → RecursiveValue (.pair x y)
  | record {owner fields} : RecursiveValue fields → RecursiveValue (.record owner fields)

def UniqueNames (δ : Decls n Key Atom) : Prop :=
  (δ.headers.map CompanionInference.Header.owner).Nodup ∧
  (∀ h ∈ δ.headers, h.labels.Nodup) ∧
  (δ.members.map CompanionInference.Member.name).Nodup

/-- Placement, conversion and a declarative field derivation determine
the block to which the packet typing rules apply. -/
def Component (stage : Stage n Key Atom) (depth : Nat) (δ : Decls n Key Atom)
    (σ : Interface n Key Atom) (Γ : List Layout) (bs : List (CoreBinding n Key))
    (body : FieldInference.Program n Key Atom) (l : Layout) (c : CoreComp n Key) : Prop :=
  UniqueNames δ ∧
  ∃ placed converted block,
    CompanionInference.Placed δ body [] δ.members placed ∧
    stage depth placed = some converted ∧
    FieldInference.Compiles (MethodInference.declarations (CompanionInference.roles δ))
      Γ converted l block ∧ BlockTyping σ block bs c

/-- A candidate is justified by checking the entire group at that very type.
The effect of forming the recursive value must be empty. -/
def Family (stage : Stage n Key Atom) (depth : Nat) (δ : Decls n Key Atom)
    (σ : Interface n Key Atom) (Γ : List Layout) (bs : List (CoreBinding n Key))
    (l : Layout) (rhs : Term n Key Atom) (t : CoreType n Key) : Prop :=
  Component stage (depth+1) δ σ (l :: Γ) (.mono (pureType t) :: bs) (.last rhs) l (pureType t)

/-- Only the observable uses of a binding matter. Each use can select a
different member of the family and then weaken that pure computation. -/
def Offers (σ : Interface n Key Atom) (family : CoreType n Key → Prop)
    (b : CoreBinding n Key) : Prop :=
  ∀ c, RecursiveEffects.BindingTyping (Model n Key) (rowView n Key) σ.ops b c ↔
    ∃ t, family t ∧ Comp.le (Model n Key) (pureType t) c

/-- Even an unused group must admit at least one typing. -/
inductive Typing (stage : Stage n Key Atom) : Nat → Decls n Key Atom →
    Interface n Key Atom → List Layout → List (CoreBinding n Key) →
      Program n Key Atom → Layout → CoreComp n Key → Prop where
  | finish {depth δ σ Γ bs body l c} : Component stage depth δ σ Γ bs body l c →
      Typing stage depth δ σ Γ bs (.finish body) l c
  | group {depth δ σ Γ bs l rhs tail b result c} :
      RecursiveValue rhs →
      (∃ t, Family stage depth δ σ Γ bs l rhs t) →
      Offers σ (Family stage depth δ σ Γ bs l rhs) b →
      Typing stage (depth+1) δ σ (l :: Γ) (b :: bs) tail result c →
      Typing stage depth δ σ Γ bs (.group l rhs tail) result c

variable {stage : Stage n Key Atom} {depth : Nat} {δ : Decls n Key Atom}
variable {p : Protocol Key Atom α} {ρ : α → CoreComp n Key}
variable {Γ : List Layout} {ctx : Ctx n Key α} {bs : List (CoreBinding n Key)}
variable {l : Layout} {rhs : Term n Key Atom} {src : Program n Key Atom}

theorem functions_iff : functions rhs = true ↔ RecursiveValue rhs := by
  constructor
  · induction rhs with
    | lam => exact fun _ => .lam
    | pair _ _ left right =>
      intro h
      obtain ⟨x, y⟩ := Bool.and_eq_true_iff.mp h
      exact .pair (left x) (right y)
    | record _ _ ih => exact fun h => .record (ih h)
    | _ => intro h; contradiction
  · intro value
    induction value with
    | lam => rfl
    | pair _ _ left right => exact Bool.and_eq_true_iff.mpr ⟨left, right⟩
    | record _ ih => exact ih

theorem distinct_iff : CompanionInference.distinct δ = true ↔ UniqueNames δ := by
  simp [CompanionInference.distinct, UniqueNames, and_assoc]

/-- A witness is available for every nonempty family. The one-parameter
signature maps nonmembers to a known member. This choice is proof-only. -/
theorem offers_exists (σ : Interface n Key Atom) {family : CoreType n Key → Prop}
    (nonempty : ∃ t, family t) : ∃ b, Offers σ family b := by
  classical
  obtain ⟨first, admitted⟩ := nonempty
  let pick := fun i : Fin 1 → CoreType n Key => pureType (if family (i 0) then i 0 else first)
  refine ⟨.signature 1 pick, fun c => ?_⟩
  erw [RecursiveEffects.BindingTyping.signature_iff]
  constructor
  · rintro ⟨i, le⟩
    refine ⟨if family (i 0) then i 0 else first, ?_, le⟩
    by_cases h : family (i 0) <;> simp [h, admitted]
  · rintro ⟨t, member, le⟩
    exact ⟨fun _ => t, by simpa [pick, member] using le⟩

variable [DecidableEq Key]

theorem partUsing_iff (related : Related (p.eval ρ) ρ ctx bs)
    (body : FieldInference.Program n Key Atom) (layout : Layout) (c : CoreComp n Key) :
    (∃ out, partUsing stage depth δ p body Γ ctx = some out ∧
      out.layout = layout ∧ Instance out.scheme ρ c) ↔
    Component stage depth δ (p.eval ρ) Γ bs body layout c := by
  constructor
  · rintro ⟨out, ok, rfl, typed⟩
    unfold partUsing at ok
    split at ok
    · rename_i distinct
      obtain ⟨placed, h, next⟩ := Option.bind_eq_some_iff.mp ok
      obtain ⟨converted, he, next⟩ := Option.bind_eq_some_iff.mp next
      obtain ⟨block, _, eq⟩ := Option.bind_eq_some_iff.mp next
      cases Option.some.inj eq
      exact ⟨distinct_iff.mp distinct, placed, converted, block.block,
        (CompanionInference.place_exact _ _ _ _ _).mp h, he, block.derives,
        (OperationPackets.compile_exact _ _ _ _ _ _ related).mp typed⟩
    · contradiction
  · rintro ⟨distinct, placed, converted, block, h, he, derivation, typed⟩
    have placedOk := (CompanionInference.place_exact _ _ _ _ _).mpr h
    refine ⟨⟨layout, code block, OperationPackets.compile p ctx block⟩, ?_, rfl,
      (OperationPackets.compile_exact _ _ _ _ _ _ related).mpr typed⟩
    simp [partUsing, distinct_iff.mpr distinct, placedOk, he, derivation.complete]

/-- The shared slot supplies only the value type. Arbitrary changes to
its row leave both the packet interface and the outer bindings intact. -/
theorem family_iff (related : Related (p.eval ρ) ρ ctx bs) (x : CoreComp n Key) :
    (∃ group, partUsing stage (depth+1) δ (p.rename some) (.last rhs) (l :: Γ)
        (inside ctx) = some group ∧ group.layout = l ∧ Instance (tie group.scheme) ρ x) ↔
      Family stage depth δ (p.eval ρ) Γ bs l rhs x.1 := by
  have inner : Related ((p.rename some).eval (extend (m := Model n Key) ρ x))
      (extend ρ x) (inside ctx) (.mono (pureType x.1) :: bs) := by
    rw [Protocol.lift]
    exact (related.lift x).mono (.pure (.var none))
  simp only [tie_exact]
  rw [partUsing_iff inner, Protocol.lift]
  rfl

variable {group : FieldInference.Artifact n Key Atom (l :: Γ) (Option α)}

theorem tie_iff (related : Related (p.eval ρ) ρ ctx bs)
    (ok : partUsing stage (depth+1) δ (p.rename some) (.last rhs) (l :: Γ)
      (inside ctx) = some group) (same : group.layout = l) (x : CoreComp n Key) :
    Instance (tie group.scheme) ρ x ↔ Family stage depth δ (p.eval ρ) Γ bs l rhs x.1 := by
  rw [← family_iff related x]
  simp [ok, same]

/-- The observable uses of an exposed group agree exactly with the
declarative family, including weakening at a use. -/
theorem expose_iff (related : Related (p.eval ρ) ρ ctx bs)
    (ok : partUsing stage (depth+1) δ (p.rename some) (.last rhs) (l :: Γ)
      (inside ctx) = some group) (same : group.layout = l) (c : CoreComp n Key) :
    Instance (expose (tie group.scheme)) ρ c ↔
      ∃ t, Family stage depth δ (p.eval ρ) Γ bs l rhs t ∧ Comp.le (Model n Key) (pureType t) c := by
  rw [expose_exact]
  constructor
  · rintro ⟨x, typed, le⟩
    exact ⟨x.1, (tie_iff related ok same x).mp typed, le⟩
  · rintro ⟨t, typed, le⟩
    exact ⟨pureType t, (tie_iff related ok same (pureType t)).mpr typed, le⟩

theorem related_group {b : CoreBinding n Key} (related : Related (p.eval ρ) ρ ctx bs)
    (ok : partUsing stage (depth+1) δ (p.rename some) (.last rhs) (l :: Γ)
      (inside ctx) = some group) (same : group.layout = l)
    (offers : Offers (p.eval ρ) (Family stage depth δ (p.eval ρ) Γ bs l rhs) b) :
    Related (p.eval ρ) ρ (expose (tie group.scheme) :: ctx) (b :: bs) :=
  related.cons fun c => by
    have rule := (expose_iff related ok same c).trans (offers c).symm
    unfold Instance at rule
    exact rule

/-- Exactness includes the existence of the inferred artifact. For a
fixed static interpretation, a derivation constructs both a successful
elaboration and an instance of the public scheme. -/
theorem inferUsing_iff (related : Related (p.eval ρ) ρ ctx bs)
    (src : Program n Key Atom) (layout : Layout) (c : CoreComp n Key) :
    (∃ out, inferUsing stage depth δ p Γ ctx src = some out ∧
      out.layout = layout ∧ Instance out.scheme ρ c) ↔
    Typing stage depth δ (p.eval ρ) Γ bs src layout c := by
  induction src generalizing depth Γ ctx bs with
  | finish body =>
    constructor
    · rintro ⟨out, ok, same, typed⟩
      rw [inferUsing] at ok
      obtain ⟨part, built, eq⟩ := Option.bind_eq_some_iff.mp ok
      cases Option.some.inj eq
      exact .finish ((partUsing_iff related body layout c).mp ⟨part, built, same, typed⟩)
    · rintro ⟨derivation⟩
      obtain ⟨part, built, same, typed⟩ := (partUsing_iff related body layout c).mpr derivation
      refine ⟨⟨part.layout, .finish part.code, part.scheme⟩, ?_, same, typed⟩
      simp [inferUsing, built]
  | group l rhs tail ih =>
    constructor
    · rintro ⟨out, ok, result, typed⟩
      rw [inferUsing] at ok
      obtain ⟨_, guard, ok⟩ := Option.bind_eq_some_iff.mp ok
      have fn : functions rhs = true := by split at guard <;> first | assumption | contradiction
      obtain ⟨group, built, ok⟩ := Option.bind_eq_some_iff.mp ok
      split at ok
      · rename_i same
        obtain ⟨more, rest, eq⟩ := Option.bind_eq_some_iff.mp ok
        cases Option.some.inj eq
        obtain ⟨⟨x, fixed⟩, client⟩ := (combine_exact _ _ _ _).mp typed
        have nonempty := Exists.intro x.1 ((tie_iff related built same x).mp fixed)
        obtain ⟨b, offers⟩ := offers_exists (p.eval ρ) nonempty
        exact .group (functions_iff.mp fn) nonempty offers
          ((ih (related_group related built same offers)).mp ⟨more, rest, result, client⟩)
      · contradiction
    · rintro (_ | ⟨fn, ⟨t, member⟩, offers, derivation⟩)
      obtain ⟨group, built, same, fixed⟩ := (family_iff related (pureType t)).mpr member
      obtain ⟨more, rest, result, client⟩ :=
        (ih (related_group related built same offers)).mpr derivation
      have typed := (combine_exact (tie group.scheme) more.scheme ρ c).mpr
        ⟨⟨pureType t, fixed⟩, client⟩
      simp [inferUsing, functions_iff.mpr fn, built, same, rest, result, typed]

/-- The public scheme characterizes all result computations at the
inferred layout, for each fixed interpretation of the captured slots. -/
theorem inferUsing_exact {out : Artifact n Key Atom Γ α}
    (ok : inferUsing stage depth δ p Γ ctx src = some out)
    (related : Related (p.eval ρ) ρ ctx bs) (c : CoreComp n Key) :
    Instance out.scheme ρ c ↔ Typing stage depth δ (p.eval ρ) Γ bs src out.layout c := by
  rw [← inferUsing_iff related]
  simp [ok]

theorem infer_exact {out : Artifact n Key Atom Γ α}
    (ok : RecursiveExecution.infer δ p Γ ctx src = some out)
    (related : Related (p.eval ρ) ρ ctx bs) (c : CoreComp n Key) :
    Instance out.scheme ρ c ↔ Typing unchanged 0 δ (p.eval ρ) Γ bs src out.layout c :=
  inferUsing_exact (stage := unchanged) (depth := 0) ok related c

/-- Closed lexical scope leaves no context-agreement premise. Packet
signatures can still depend on the caller's assignment. -/
theorem closed_iff (p : Protocol Key Atom α) (ρ : α → CoreComp n Key)
    (src : Program n Key Atom) (layout : Layout) (c : CoreComp n Key) :
    (∃ out, inferUsing stage depth δ p [] [] src = some out ∧
      out.layout = layout ∧ Instance out.scheme ρ c) ↔
    Typing stage depth δ (p.eval ρ) [] [] src layout c :=
  inferUsing_iff (p := p) (RecursiveEffects.EnvRel.nil _ _ _ ρ) src layout c

end Yulang.UnifiedInference.RecursiveJudgment
