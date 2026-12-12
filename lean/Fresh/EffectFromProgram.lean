import Fresh.EffectFromFunction

/-! A resolved invocation of a pure function with a record pattern.
    No graph, slot count, default type, field table or constraints
    are supplied by the client. -/
namespace Fresh.Effect.Branch.Regular.Nested.Args.Source
open Build Yulang

structure Program where
  params : List Decl
  positional : List Nat
  body : Term
  args : Arguments

namespace Program
variable (p : Program)

abbrev count := p.positional.length + p.params.length
abbrev size := width p.count

variable {k : Nat} (Γ : Context k) (bank : Slots k p.count) (tag : Ref k)

def generateAt : Build k (Signature k × Actual k) :=
  Build.bind (defineFn p.positional p.body Γ p.params bank) fun sig =>
  Build.bind (p.args.generate Γ empty tag) fun call =>
  Build.pure (sig,call)

def lowerAt : Option (Site 0 k) :=
  (p.generateAt Γ bank tag).map fun ⟨⟨sig,act⟩,cs⟩ =>
    ⟨⟨sig.fn.nodes,{output := .zero,base := cs},sig.fn.root⟩,sig.params,act.view,act.call⟩

abbrev generate := p.generateAt empty (fresh p.count) (token p.count)
abbrev lower := p.lowerAt empty (fresh p.count) (token p.count)

def infer : Stage (Answer 0 p.size) :=
  match p.lower with
  | none => .fail
  | some site => site.infer

/-- The source judgment mentions neither the compiler nor a successful
    solver call. All field checks and positional applications share v. -/
def TypesAt {S : Type} (z : Ref k) (m : Graph 0 S) (v : Ref k → S) :=
  ∃ (sig : Signature k) (act : Actual k) (input : Input (Ref k)),
    Defines (order m v) p.positional p.body Γ p.params bank sig ∧
    p.args.Types (order m v) Γ empty tag act ∧
    Supplies sig.params act.view act.call input ∧
    RegularNestedModels.Realizes (layout sig.fn.nodes) m Structural.rowLe v ∧
    Pattern.Typing sig.params (order m v) input.src ∧
    Applied sig.fn.nodes (order m v) sig.fn.root input.rest z

theorem generateAt_exact (le : Order k) (sig act) :
    Yields le (p.generateAt Γ bank tag) (sig,act) ↔
      Defines le p.positional p.body Γ p.params bank sig ∧
        p.args.Types le Γ empty tag act := by
  simp only [generateAt,bind_iff,pure_iff,define_exact,Arguments.exact,Prod.mk.injEq]
  constructor
  · rintro ⟨_,f,_,a,rfl,rfl⟩
    exact ⟨f,a⟩
  · exact fun h => ⟨_,h.1,_,h.2,rfl,rfl⟩

theorem lowerAt_exact {S : Type} (z : Ref k) (s) (m : Graph 0 S) (v) :
    (∃ site, p.lowerAt Γ bank tag = some site ∧ site.Typing z s m v) ↔ p.TypesAt Γ bank tag z m v := by
  constructor
  · rintro ⟨site,h,arg,supply,⟨real,_,cs,_⟩,fields,applied⟩
    obtain ⟨⟨⟨sig,act⟩,edges⟩,gen,rfl⟩ := Option.map_eq_some_iff.mp h
    obtain ⟨f,a⟩ := (p.generateAt_exact Γ bank tag (order m v) sig act).mp ⟨edges,gen,cs⟩
    exact ⟨sig,act,arg,f,a,supply,real,fields,applied⟩
  · rintro ⟨sig,act,arg,f,a,supply,real,fields,applied⟩
    obtain ⟨edges,gen,cs⟩ := (p.generateAt_exact Γ bank tag _ sig act).mpr ⟨f,a⟩
    exact ⟨_,Option.map_eq_some_iff.mpr ⟨_,gen,rfl⟩,arg,supply,
      ⟨real,fun _ _ e => by contradiction,cs,fun _ e => by contradiction⟩,fields,applied⟩

abbrev Typing {S : Type} (z : Ref p.size) (m : Graph 0 S) (v : Ref p.size → S) :=
  p.TypesAt empty (fresh p.count) (token p.count) z m v

theorem lower_exact {S : Type} (z : Ref p.size) (s) (m : Graph 0 S) (v) :
    (∃ site, p.lower = some site ∧ site.Typing z s m v) ↔ p.Typing z m v :=
  p.lowerAt_exact empty (fresh p.count) (token p.count) z s m v

theorem inferred (ans) : p.infer = .ready ans ↔
    ∃ site, p.lower = some site ∧ site.infer = .ready ans := by
  cases h : p.lower <;> simp [infer,h]

end Program
end Fresh.Effect.Branch.Regular.Nested.Args.Source
