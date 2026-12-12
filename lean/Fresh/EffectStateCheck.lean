import Fresh.EffectStateRun

/-! Infer shared storage at a recursive handler, inspect the two inputs
    before subtraction, and include the initial contents among producers. -/
namespace Fresh.Effect
open Interval
open Named (Term eval)

namespace Cell
variable (s : Cell) {a : Shape} {n : Nat}

/-- Ignore other operations and requests at other positions. A visible
    request with no state argument must not silently drop a constraint. -/
def unary (rows : Groups n) (z : Place n) : Bool :=
  ((rows.capture z s.write).instances ++ (rows.capture z s.read).instances).all
    fun args => args.length == 1

theorem unary_exact (rows : Groups n) (z : Place n) :
    s.unary rows z = true ↔
      ∀ args, (args ∈ (rows.capture z s.write).instances ∨
        args ∈ (rows.capture z s.read).instances) → args.length = 1 := by
  simp only [unary,List.all_eq_true,List.mem_append,beq_iff_eq]

def initialized (p : Plan [] a) (initial : Term) (base : Center.System)
    (reserved : List Nat) : StateProblem :=
  let q := s.problem p base reserved
  { q with bounds := (Parameter.put initial).merge q.bounds }

theorem initialized_exact (p : Plan [] a) (initial base reserved v ρ) :
    let q := s.initialized p initial base reserved
    (∃ out, q.infer v = some out ∧ Center.Admits v out ρ) ↔
      Center.Satisfies v base ρ ∧ Center.Le v (eval ρ initial) (ρ q.center) ∧
      s.Fits p.rows (home _) q.center v ρ := by
  simp only [StateProblem.principal,← interval_exact,← Parameter.stores_exact,
    StateProblem.Fits,initialized,problem,Center.Holds,Parameter.merge,Parameter.put,
    List.nil_append,List.singleton_append,List.forall_mem_cons,and_assoc]

/-- A contract for an arbitrary client, including one that branches
    on a read. The client knows the type it requested, not the center.
    Nothing about the implementation of the handler occurs here. -/
inductive Client {α : Type} (rows : Groups n) (z : Place n) (u : Nat)
    (typeOf : Nat → Named.Value) (v : Center.Declarations) (ρ : Substitution)
    (P : α → Prop) : Trace n α → Prop where
  | ret {a : α} (done : P a) : Client rows z u typeOf v ρ P (.ret a)
  | write {t : Term} {x : Nat} {k : Nat → Trace n α} (visible : s.Reaches rows z s.write t)
      (typed : Center.Le v (typeOf x) (eval ρ t))
      (next : Client rows z u typeOf v ρ P (k u)) :
      Client rows z u typeOf v ρ P (.ask (origin z.zone s.write) x k)
  | read {t : Term} {x : Nat} {k : Nat → Trace n α} (visible : s.Reaches rows z s.read t)
      (next : ∀ y, Center.Le v (typeOf y) (eval ρ t) → Client rows z u typeOf v ρ P (k y)) :
      Client rows z u typeOf v ρ P (.ask (origin z.zone s.read) x k)
  | other {o : Mark n} {x : Nat} {k : Nat → Trace n α} (visible : rows.Has o) (w : o ≠ origin z.zone s.write)
      (r : o ≠ origin z.zone s.read) (next : ∀ y, Client rows z u typeOf v ρ P (k y)) :
      Client rows z u typeOf v ρ P (.ask o x k)

end Cell

namespace StateHandler
variable {a : Shape}

def prepare (h : StateHandler) (e : Source [] a) (initial : Term)
    (base : Center.System) (reserved : List Nat) : Option StateProblem :=
  h.infer.bind fun s => e.lower.bind fun p =>
    if s.unary p.rows (home _) then some (s.initialized p initial base reserved) else none

theorem prepare_exact (h : StateHandler) (e : Source [] a) (initial base reserved q) :
    h.prepare e initial base reserved = some q ↔
      ∃ s p, h.infer = some s ∧ e.lower = some p ∧ s.unary p.rows (home _) = true ∧
        s.initialized p initial base reserved = q := by
  simp only [prepare,Option.bind_eq_some_iff]
  constructor
  · rintro ⟨s,i,p,l,m⟩
    split at m
    · exact ⟨s,p,i,l,by assumption,Option.some.inj m⟩
    · contradiction
  · rintro ⟨s,p,i,l,u,rfl⟩
    exact ⟨s,i,p,l,by rw [ite_eq_left u]⟩

/-- Result types in the general shape language describe latent effects.
    They do not assign a base type to an arbitrary numeric payload. -/
theorem checked {h : StateHandler} {e : Source [] a} {initial base reserved q v out ρ}
    (ok : h.prepare e initial base reserved = some q)
    (solved : q.infer v = some out) (adm : Center.Admits v out ρ) :
    ∃ s p, h.infer = some s ∧ e.lower = some p ∧ Center.Satisfies v base ρ ∧
      Center.Le v (eval ρ initial) (ρ q.center) ∧ s.Fits p.rows (home _) q.center v ρ ∧
      ∀ u old, (h.run (home _) u p.execute old).Fits
        (denotes (s.remaining p.rows (home _)).events) (fun x => Models a p.summary.2 x.1) := by
  obtain ⟨s,p,i,l,_,rfl⟩ := (prepare_exact ..).mp ok
  obtain ⟨b,init,fit⟩ := (s.initialized_exact p initial base reserved v ρ).mp ⟨out,solved,adm⟩
  exact ⟨s,p,i,l,b,init,fit,fun u old => (residual i (home _) u old p.inferred).mono
    (fun _ m => (Groups.events_exact _ _).mpr m) (fun _ => id)⟩

/-- The same interval also suffices when a read decides which effects
    to perform next. In the read case the induction uses its particular
    demand, and on a miss it applies to every external resumption. -/
theorem preserves {n : Nat} {α : Type} {h : StateHandler} {s : Cell}
    {z : Place n} {rows u v ρ b P old} {typeOf : Nat → Named.Value} {t : Trace n α}
    (ok : h.infer = some s) (fit : s.Fits rows z b v ρ)
    (init : Center.Le v (typeOf old) (ρ b))
    (client : s.Client rows z u typeOf v ρ P t) :
    (h.run z u t old).Fits (s.remaining rows z).Has
      (fun a => P a.1 ∧ Center.Le v (typeOf a.2) (ρ b)) := by
  induction client generalizing old with
  | ret done => exact ⟨done,init⟩
  | write visible typed _ ih =>
    rw [write ok]
    exact ih (Center.trans typed (fit.1 _ visible))
  | read visible _ ih =>
    rw [read ok]
    exact ih old (Center.trans init (fit.2 _ visible)) init
  | other visible w r _ ih =>
    rw [pass ok _ _ _ _ _ _ w r]
    refine ⟨?_,fun y => ih y init⟩
    rw [Cell.remaining,Groups.subtract_exact,Fresh.Effect.residual,Groups.subtract_exact]
    exact ⟨⟨visible,.inl w⟩,.inl r⟩

end StateHandler
end Fresh.Effect
