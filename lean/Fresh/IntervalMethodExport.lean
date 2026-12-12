import Fresh.IntervalMethodGraph

/-!
Freeze resolved references alongside the interval scheme of a unary
function value. The monomorphic group uses a single joint assignment.
An external occurrence may choose a fresh one, preserving captures.
-/
namespace Fresh.Interval.Method
open Named (Term Value eval)
open LetPoly (Formula Offers signature generalize)

structure Binding where
  root : Nat
  arg : Term
  captured : List Nat
  deriving Repr

def Binding.ty (b : Binding) : Term := .arr b.arg (.var b.root)

structure Export where
  plan : Block.Plan
  scheme : Formula

namespace Block

def raw (p : Block) (b : Binding) (plan : Plan) :=
  signature b.captured b.ty (p.problem plan)

def exportAt (p : Block) (G : Components.Graph) (b : Binding) : Option Export :=
  if p.canClose G then
    let plan := p.routes (p.round G)
    (generalize p.variance (p.raw b plan)).map (Export.mk plan)
  else none

def infer (p : Block) (b : Binding) := p.exportAt p.dependencies b

def Instance (p : Block) (b : Binding) (ρ : Named.Env) (t : Value) :=
  p.Ready ∧ ∃ σ : Named.Env, (∀ i ∈ b.captured, σ i = ρ i) ∧
    p.Model σ ∧ t = .arr (eval σ b.arg) (σ b.root)

variable {p : Block} {b : Binding} {G H : Components.Graph} {x : Export}

theorem at_eq (ok : p.canClose G = true) (b) :
    p.exportAt G b =
      (generalize p.variance (p.raw b (p.routes p.discover))).map (Export.mk (p.routes p.discover)) := by
  have sub := ((canClose_exact _ _).mp ok).2
  have fixed := routes_fixed (List.Subset.trans (p.next_sound G) sub)
  simp only [exportAt,ok,↓reduceIte,fixed]

/-- Arbitrary additional installed edges, with the same group and
    declaration table, cannot change either the plan or its scheme. -/
theorem stable_export (ok : p.canClose G = true) (inc : G ⊆ H) (b) :
    p.exportAt H b = p.exportAt G b := by
  rw [at_eq (stays_ready ok inc),at_eq ok]

theorem export_ready (h : p.exportAt G b = some x) :
    p.Ready ∧ p.dependencies ⊆ G := by
  cases ok : p.canClose G with
  | false => simp [exportAt,ok] at h
  | true => exact (canClose_exact _ _).mp ok

theorem export_data (h : p.exportAt G b = some x) :
    p.Records x.plan ∧ generalize p.variance (p.raw b x.plan) = some x.scheme := by
  have ready := export_ready h
  rw [at_eq ((canClose_exact _ _).mpr ready)] at h
  obtain ⟨q,hq,rfl⟩ := Option.map_eq_some_iff.mp h
  exact ⟨resolved ready.1,hq⟩

theorem raw_exact (ready : p.Ready) {plan} (rec : p.Records plan) (b ρ t) :
    Offers (p.raw b plan) p.variance ρ t ↔ p.Instance b ρ t := by
  simp only [raw,LetPoly.signature_exact,problem_exact rec,Instance,ready,true_and,Binding.ty,eval]

theorem export_exact (h : p.exportAt G b = some x) (ρ t) :
    Offers x.scheme p.variance ρ t ↔ p.Instance b ρ t := by
  obtain ⟨rec,ok⟩ := export_data h
  exact (exists_congr fun _ => LetPoly.generalize_exact ok _).trans
    (raw_exact (export_ready h).1 rec b ρ t)

theorem principal_at (p : Block) (G b ρ t) :
    (∃ x, p.exportAt G b = some x ∧ Offers x.scheme p.variance ρ t) ↔
      p.dependencies ⊆ G ∧ p.Instance b ρ t := by
  constructor
  · rintro ⟨x,h,o⟩
    exact ⟨(export_ready h).2,(export_exact h _ _).mp o⟩
  · rintro ⟨sub,ins⟩
    have ready := ins.1
    have raw := (raw_exact ready (resolved ready) b ρ t).mpr ins
    rw [at_eq ((canClose_exact _ _).mpr ⟨ready,sub⟩)]
    cases h : generalize p.variance (p.raw b (p.routes p.discover)) with
    | none =>
      obtain ⟨τ,ok⟩ := raw
      exact False.elim ((LetPoly.generalize_rejection _ _).mp h ⟨_,ok⟩)
    | some q =>
      exact ⟨⟨_,q⟩,rfl,(exists_congr fun _ => LetPoly.generalize_exact h _).mpr raw⟩

theorem principal (p : Block) (b ρ t) :
    (∃ x, p.infer b = some x ∧ Offers x.scheme p.variance ρ t) ↔ p.Instance b ρ t :=
  (p.principal_at _ _ _ _).trans (and_iff_right (List.Subset.refl _))

theorem accepted (p : Block) (b) :
    (∃ x, p.infer b = some x) ↔ p.Ready ∧ ∃ σ, p.Model σ := by
  constructor
  · rintro ⟨x,h⟩
    have ready := (export_ready h).1
    obtain ⟨rec,run⟩ := export_data h
    have yes : ∃ σ, Center.Satisfies p.variance (p.raw b x.plan).clauses σ := by
      unfold generalize at run
      obtain ⟨_,h,_⟩ := Option.map_eq_some_iff.mp run
      exact (Center.infer_exact _ _).mp ⟨_,h⟩
    obtain ⟨ρ,t,o⟩ := (LetPoly.split_sat _ _).mp yes
    obtain ⟨_,σ,_,sat,_⟩ := (raw_exact ready rec _ _ _).mp o
    exact ⟨ready,σ,sat⟩
  · rintro ⟨ok,σ,sat⟩
    obtain ⟨x,h,_⟩ := (p.principal b σ (.arr (eval σ b.arg) (σ b.root))).mpr
      ⟨ok,σ,fun _ _ => rfl,sat,rfl⟩
    exact ⟨x,h⟩

theorem rejection (p : Block) (b) :
    p.infer b = none ↔ ¬ (p.Ready ∧ ∃ σ, p.Model σ) := by
  rw [← accepted,← Option.isSome_iff_exists,Option.not_isSome_iff_eq_none]

/-- All saved references agree with a single realization of this use.
    The next use can change the payloads, retaining all identities. -/
theorem frozen (h : p.exportAt G b = some x) {ρ t} (use : Offers x.scheme p.variance ρ t) :
    ∃ σ : Named.Env, (∀ i ∈ b.captured, σ i = ρ i) ∧ p.Model σ ∧ t = eval σ b.ty ∧
      ∀ s m, (s,m) ∈ x.plan → p.Picks s m ∧ (∃ a, σ s.recv = .app m.owner a) ∧
        ∀ n ∈ p.members, n.owner = m.owner → n.key = s.key → n = m := by
  obtain ⟨ok,σ,cap,sat,eq⟩ := (export_exact h _ _).mp use
  refine ⟨σ,cap,sat,eq,?_⟩
  intro s m site
  obtain ⟨mem,pick⟩ := ((export_data h).1 s m).mp site
  exact ⟨pick,fixed_member ok sat mem pick⟩

end Block
end Fresh.Interval.Method
