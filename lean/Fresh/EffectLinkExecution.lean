import Fresh.EffectLinkOutcome

/-! Execution uses a pure implementation for the group's exported
    scalar functions. Its contract is local to the chosen environment.
    The concrete operation tree comes from direct calls and defaults. -/
namespace Fresh.Effect.Branch.Regular.Nested.Args.Source.Link
open Defaults Yulang Fresh.Interval

variable {k : Nat} {S : Type} {fs : Functions}

def Scalar.Accepts : Scalar → Value → Prop
  | .int, .num _ | .bool, .bit _ => True
  | _, _ => False

theorem Scalar.accepts_iff {le : Order k} (ok : Proper le) (s : Scalar) (v : Value) :
    s.Accepts v ↔ Holds le s.ref v := by
  cases s <;> cases v
  · exact ⟨fun _ => ok.refl _,fun _ => trivial⟩
  · exact ⟨False.elim,ok.noInt⟩
  · exact ⟨False.elim,ok.noBool⟩
  · exact ⟨fun _ => ok.refl _,fun _ => trivial⟩

def Implements (p : Scc.Program) (ρ : Named.Env) (impl : Nat → Value → Outcome Value) :=
  ∀ i sig, Admits p ρ i sig → ∀ w, sig.arg.Accepts w → (impl i w).Safe sig.out.Accepts

def Block.Respects (e : Block) (ρ : Named.Env) (impl : Nat → Value → Outcome Value) :=
  ∀ plan, Scc.Online.Resolves e.group [] e.group.dots plan →
    (e.group.program plan).Valid ρ → Implements (e.group.program plan) ρ impl

/-- A missing returned value marks exhaustion of evaluation depth.
    A stuck implementation instead produces the tree's failure node. -/
def Post (p : Returned → Prop) : Option Returned → Prop
  | none => True
  | some r => p r

def Uses.run (impl : Nat → Value → Outcome Value) (env : Store) (e : Frame) :
    Uses fs → Tree (Option Returned)
  | .result i => .lift ((e i).map some)
  | .letVal x rhs b => (Tree.lift (rhs.run (store e))).bind fun w =>
      b.run impl env (save e x (.scalar w))
  | .call x i args b => ((fs.get i).invoke env (store e) args).bind fun ret =>
      b.run impl env (save e x ret)
  | .apply x fn arg b =>
    (Tree.lift (do
      let r ← e fn
      let w ← arg.run (store e)
      r.apply w)).bind fun next => b.run impl env (save e x next)
  | .invoke x i arg b => (Tree.lift (arg.run (store e))).bind fun w =>
      match impl i w with
      | .timeout => .done none
      | .stuck => .fail
      | .ok v => b.run impl env (save e x (.scalar v))

def Block.run (e : Block) (impl : Nat → Value → Outcome Value) :=
  e.body.run impl e.captured (Poly.frame e.captured)

theorem Declarations.bare {Γ : Context k} {m : Graph 0 S} {v a}
    (h : Declarations Γ m v fs a) :
    RegularNestedModels.Realizes (layout (fun _ => .var)) m Structural.rowLe v := by
  induction fs with
  | nil => exact h
  | cons _ _ ih => exact ih h.2

theorem Uses.run_typed {p ρ Γ tag} {m : Graph 0 S} {v : Ref k → S}
    {row s} {b : Uses fs} {a z impl env e}
    (h : b.Types p ρ Γ tag m v row s a z) (u : Unique a) (contract : Implements p ρ impl)
    (base : ∀ ns, BaseScope ns Γ)
    (cap : Valid (order m v) Γ env) (aligned : Poly.Aligned (order m v) s e)
    (bare : RegularNestedModels.Realizes (layout (fun _ => .var)) m Structural.rowLe v)
    (real : Joint.Real m v s) :
    Joint.Bounded b.ops (Post fun ret => ∃ ns, RegularNestedModels.Realizes (layout ns) m Structural.rowLe v ∧
        Returned.Typed ns (order m v) z ret) (b.run impl env e) := by
  have ok := proper bare
  induction b generalizing s e with
  | result i =>
    obtain ⟨entry,hit,rfl⟩ := h
    obtain ⟨r,get,ty⟩ := aligned _ _ hit
    rw [run,get]
    exact Joint.Bounded.pure ⟨_,real _ _ hit,ty⟩
  | letVal x rhs b ih =>
    obtain ⟨t,typed,rest⟩ := h
    obtain ⟨w,eq,mem⟩ := rhs.safe ok (Poly.ctx_valid aligned) typed
    rw [run,eq]
    exact ih rest u (Poly.save_aligned (entry := Poly.plain t) (r := .scalar w) aligned ⟨rfl,mem⟩)
      (real.extend bare)
  | call x i args b ih =>
    obtain ⟨entry,typed,rest⟩ := h
    have call := (Joint.invokes_iff ..).mp typed |>.1
    have firstSafe := Joint.invoke_safe call u.split.1 base cap (Poly.ctx_valid aligned)
    have layoutOK : RegularNestedModels.Realizes (layout entry.nodes) m Structural.rowLe v := by
      obtain ⟨_,_,_,_,_,_,_,valid,_,_,rfl⟩ := call
      exact valid
    rw [run,ops]
    exact Joint.Bounded.seq firstSafe fun r mem =>
      ih rest u.split.2 (Poly.save_aligned (entry := entry) aligned mem) (real.extend layoutOK)
  | apply x fn arg b ih =>
    obtain ⟨g,hit,t,typed,⟨z',n⟩,⟨left,app,eq⟩,body⟩ := h
    change n = _ at eq
    subst n
    obtain ⟨r,get,member⟩ := aligned _ _ hit
    obtain ⟨w,argEq,mem⟩ := arg.safe ok (Poly.ctx_valid aligned) typed
    obtain ⟨next,applied,nextTy⟩ := member.resume ok left app mem
    simp only [run,get,argEq,Option.bind_eq_bind,Option.bind_some,applied]
    exact ih body u (Poly.save_aligned (entry := ⟨g.nodes,_⟩) aligned nextTy)
      (real.extend (real fn g hit))
  | invoke x i arg b ih =>
    obtain ⟨sig,admitted,t,typed,sub,rest⟩ := h
    obtain ⟨w,eq,mem⟩ := arg.safe ok (Poly.ctx_valid aligned) typed
    have input := (sig.arg.accepts_iff ok w).mpr (ok.up sub mem)
    have safe := contract i sig admitted w input
    simp only [run,eq,Tree.lift,Tree.bind]
    cases hImpl : impl i w <;> rw [hImpl] at safe
    · refine ⟨trivial,?_⟩
      intro ops r path
      cases path
      exact List.nil_sublist _
    · contradiction
    · rename_i v'
      have output := (sig.out.accepts_iff ok v').mp safe
      exact ih rest u (Poly.save_aligned (entry := Poly.plain sig.out.ref)
        (r := .scalar v') aligned ⟨rfl,output⟩) (real.extend bare)

theorem Block.run_typed (e : Block) {ρ z n} {m : Graph 0 S} {v row impl}
    (h : e.Typing ρ z n m v row) (ok : e.Respects ρ impl) :
    Joint.Bounded e.body.ops (Post fun r => ∃ ns, RegularNestedModels.Realizes (layout ns) m Structural.rowLe v ∧
        Returned.Typed ns (order m v) ⟨z,n⟩ r) (e.run impl) := by
  obtain ⟨decl,plan,resolve,valid,typed⟩ := h
  have bare := Declarations.bare decl
  have properLe := proper bare
  have u : Unique (last (m := space e.fns) (l := e.body.count) (fresh e.count)) :=
    (unique _).split.2
  refine Uses.run_typed typed u (ok plan resolve valid) (fun _ => Poly.frozen_base _)
    (Poly.frozen_valid properLe _) (Poly.initial_aligned properLe _) bare ?_
  intro i entry eq
  obtain ⟨_,_,rfl⟩ := Option.map_eq_some_iff.mp eq
  exact bare

end Fresh.Effect.Branch.Regular.Nested.Args.Source.Link
