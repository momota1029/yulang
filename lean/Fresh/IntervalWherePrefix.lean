import Fresh.IntervalWhereLoop
import Fresh.IntervalWhereResolve

/-! Two readings of unary rules R (F a) with children S (G₁ ... (Gₙ a)).
    One builds ordinary impl declarations. The other analyzes expansion
    even when these declarations would fail the strict size test. -/
namespace Fresh.Interval.Where.Prefix
open Named (Tree Term Value eval)
open Stack (Frame)

def wrap {α} : List String → Tree α → Tree α
  | [], t => t
  | f :: fs, t => .app f (wrap fs t)

def tags : Value → List String
  | .app f t => f :: tags t
  | _ => []

def payload : Value → Value
  | .app _ t => payload t
  | t => t

def encode (g : Goal) : Stack.Goal := ⟨g.role,tags (g.args.headD .any)⟩

def embed (u : Value) (g : Stack.Goal) : Goal := ⟨g.role,[wrap g.word u]⟩

def pattern (b : Stack.Goal) : Pattern := ⟨b.role,[wrap b.word (.var 0)]⟩

structure Clause where
  frame : Frame
  needs : List Stack.Goal
  outputs : List (Nat × Output) := []
  equations : List (Output × Output) := []

def Clause.rule (c : Clause) : Rule :=
  ⟨⟨c.frame.1,[.app c.frame.2 (.var 0)]⟩,c.needs.map pattern,c.outputs,c.equations⟩

structure Program where
  visible : List Nat
  clause : Nat → Clause

namespace Program
variable (p : Program)

def registry : Registry := ⟨p.visible,fun i => (p.clause i).rule⟩

def pick (f : Frame) :=
  Qualified.unique (p.visible.filter fun i => decide ((p.clause i).frame = f))

def system : Stack.System :=
  ⟨p.visible.map (fun i => (p.clause i).frame),fun f =>
    match p.pick f with
    | none => []
    | some i => (p.clause i).needs⟩

def loops (q : Nat) (u : Value) := Stack.loops p.system ⟨q,tags u⟩

theorem candidate (q f u i) : p.registry.Candidate ⟨q,[.app f u]⟩ i ↔
    i ∈ p.visible ∧ (p.clause i).frame = (q,f) := by
  simp only [Registry.Candidate,registry,Clause.rule,Pattern.Matches,Pattern.apply,
    List.map_cons,List.map_nil,eval,Goal.mk.injEq,List.cons.injEq,Tree.app.injEq,and_true]
  apply and_congr_right
  intro _
  constructor
  · rintro ⟨σ,rfl,rfl,_⟩
    rfl
  · intro e
    exact ⟨fun _ => u,by rw [e],by rw [e],rfl⟩

theorem selected (q f u i) :
    p.registry.Selected ⟨q,[.app f u]⟩ i ↔ p.pick (q,f) = some i := by
  simp only [Registry.Selected,candidate,pick,Qualified.unique_exact,Qualified.Only,
    List.mem_filter,decide_eq_true_eq]

theorem rules_exact (f b) :
    b ∈ p.system.rules f ↔ ∃ i, p.pick f = some i ∧ b ∈ (p.clause i).needs := by
  rw [Stack.System.rules]
  cases eq : p.pick f with
  | none =>
    split <;> simp [system,eq]
  | some i =>
    have h := (Qualified.unique_exact _ _).mp eq
    obtain ⟨m,e⟩ := List.mem_filter.mp h.1
    have vis : f ∈ p.system.heads := List.mem_map.mpr ⟨i,m,of_decide_eq_true e⟩
    rw [ite_eq_left vis]
    simp [system,eq]

theorem eval_wrap (σ w t) : eval σ (wrap w t) = wrap w (eval σ t) := by
  induction w with
  | nil => rfl
  | cons f fs ih => rw [wrap,eval,ih,wrap]

theorem children (i σ b) :
    b ∈ (p.registry.rule i).children σ ↔
    ∃ c ∈ (p.clause i).needs, embed (σ 0) c = b := by
  simp only [registry,Clause.rule,Rule.children,List.map_map,List.mem_map,
    Function.comp_apply,pattern,Pattern.apply,List.map_cons,List.map_nil,eval_wrap,eval,embed]

theorem edge (q f u b) :
    p.registry.Edge ⟨q,[.app f u]⟩ b ↔
    ∃ c ∈ p.system.rules (q,f), embed u c = b := by
  constructor
  · rintro ⟨i,σ,sel,hit,m⟩
    obtain ⟨c,mem,rfl⟩ := (p.children _ _ _).mp m
    have eq : σ 0 = u := by
      simp only [registry,Clause.rule,Pattern.apply,List.map_cons,List.map_nil,
        eval,Goal.mk.injEq,List.cons.injEq,Tree.app.injEq] at hit
      exact hit.2.1.2
    exact ⟨c,(p.rules_exact _ _).mpr ⟨_,(p.selected _ _ _ _).mp sel,mem⟩,by rw [eq]⟩
  · rintro ⟨c,m,rfl⟩
    obtain ⟨i,h,mem⟩ := (p.rules_exact _ _).mp m
    have sel := (p.selected q f u i).mpr h
    have eq := ((p.candidate _ _ _ _).mp sel.1).2
    refine ⟨i,fun _ => u,sel,?_,(p.children _ _ _).mpr ⟨_,mem,rfl⟩⟩
    simp [registry,Clause.rule,Pattern.apply,eval,eq]

end Program
end Fresh.Interval.Where.Prefix
