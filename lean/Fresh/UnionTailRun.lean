import Fresh.UnionTailTyping

/-! A producer can return a pending computation through any number of
    calls. Only a value consumer runs it. Neither the continuation nor
    the handler budget is duplicated when a tail call forwards it. -/
namespace Fresh.Interval.UnionFlow.Tail
open Fresh.Effect.Branch (Term Summary)
open Fresh.Effect.Branch.Method (Body Step)
variable {n : Nat}

inductive Pending (n : Nat) where
  | done (out : Outcome)
  | suspended (code : Term n)

def force (fuel : Nat) (hs : List (Body n)) : Pending n → Outcome
  | .done out => out
  | .suspended t =>
      Payload.reference ⟨n,Fresh.Effect.Branch.Machine.emit (wrap hs t),fuel⟩

abbrev Producer (n : Nat) := Nat → Value → Pending n

def Tree.expose (f : Runner) (forward : Producer n) (s : Store) : Tree n → Pending n
  | .leaf _ t => .suspended t
  | .jump _ i arg => match eval f s arg with
    | .ok v => forward i v
    | other => .done other
  | .split _ c a b => match eval f s c with
    | .ok (.bit true) => a.expose f forward s
    | .ok (.bit false) => b.expose f forward s
    | .ok _ => .done .stuck
    | other => .done other

def Part.expose (f : Runner) (forward : Producer n) (s : Store) : Part n → Pending n
  | .scalar x => .done (eval f s x)
  | .producer _ t => t.expose f forward s

def Part.handlers (c : Choices n) (t : Part n) : List (Body n) :=
  (t.root.map (lookup c)).getD []

theorem eval_congr (f g : Runner) (s : Store) (e : Expr)
    (eq : ∀ i ∈ e.targets, f i = g i) : eval f s e = eval g s e := by
  induction e generalizing s with
  | lit | action | read => rfl
  | call _ i a ih =>
    obtain ⟨h,m⟩ := List.forall_mem_cons.mp eq
    rw [eval,eval,h,ih _ m]
  | bind _ _ _ ia ib | binary _ _ _ _ ia ib =>
    obtain ⟨m,h⟩ := List.forall_mem_append.mp eq
    simp only [eval,ia _ m,ib _ h]
  | display _ _ ih | abort _ _ ih => rw [eval,eval,ih _ eq]
  | branch _ _ _ _ ic ia ib =>
    obtain ⟨ca,h⟩ := List.forall_mem_append.mp eq
    obtain ⟨c,l⟩ := List.forall_mem_append.mp ca
    rw [eval,eval,ic _ c,ia _ l,ib _ h]

theorem Tree.evaluation (t : Tree n) {hs use env ns} (ty : t.Check hs use env ns)
    (fuel) (f g : Runner) (forward : Producer n) (s : Store)
    (calls : ∀ i ∈ t.targets, f i = g i)
    (same : ∀ i ∈ t.edges, ∀ v, force fuel hs (forward i v) = f i v) :
    force fuel hs (t.expose f forward s) = eval g s (t.lower fuel hs) := by
  induction t with
  | leaf x t =>
    obtain ⟨out,h,_⟩ := ty
    have ok := ((wrap hs t).exact ..).mpr h
    simp only [expose,force,lower,eval,Action.eval,Action.emit,Action.prepare,
      Fresh.Effect.Branch.Method.Source.lower,ok,Option.map_some,Option.getD_some]
  | jump x i a =>
    obtain ⟨h,m⟩ := List.forall_mem_cons.mp calls
    rw [expose,lower,eval,eval_congr f g _ a m]
    cases eval g s a with
    | ok v => exact (same i (.head _) v).trans (congrFun h v)
    | _ => rfl
  | split x c a b ia ib =>
    obtain ⟨ca,r⟩ := List.forall_mem_append.mp calls
    obtain ⟨m,l⟩ := List.forall_mem_append.mp ca
    obtain ⟨pa,pb⟩ := List.forall_mem_append.mp same
    obtain ⟨_,_,ha,hb,_⟩ := ty
    rw [expose,lower,eval,eval_congr f g _ c m]
    cases eval g s c with
    | ok v =>
      cases v with
      | bit u => cases u; exact ib hb r pb; exact ia ha l pa
      | _ => rfl
    | _ => rfl

namespace Package
variable (p : Package n)

def consume (c : Choices n) (forward : Producer n) : Runner := fun i v =>
  force p.fuel ((p.decl i).part.handlers c) (forward i v)

def raw (p : Package n) (c : Choices n) : Nat → Producer n
  | 0 => fun _ _ => .done .timeout
  | depth+1 => fun i v =>
    let f := p.raw c depth
    (p.decl i).part.expose (p.consume c f) f (fun _ => v)

def reference (c : Choices n) (depth) := p.consume c (p.raw c depth)

theorem simulation {c rel} (ok : p.Coherent) (closed : p.Closed)
    (valid : p.Solution c rel) (depth : Nat) :
    ∀ i ∈ p.names, p.reference c depth i = run (p.lower c).defs depth i := by
  induction depth with
  | zero => intro _ _; rfl
  | succ depth ih =>
    intro i m
    funext v
    obtain ⟨env,checks⟩ := (valid i m).1
    have ty := checks i (((p.lower []).deps).self m)
    have calls : ∀ j ∈ (p.decl i).part.targets,
        p.consume c (p.raw c depth) j = run (p.lower c).defs depth j :=
      fun j e => ih j (closed i m j e)
    have same : ∀ j ∈ (p.decl i).part.edges, ∀ w,
        force p.fuel ((p.decl i).part.handlers c) (p.raw c depth j w) =
          p.consume c (p.raw c depth) j w := by
      intro j e w
      simp only [consume,Part.handlers,ok i m j e]
    change force p.fuel ((p.decl i).part.handlers c)
        ((p.decl i).part.expose (p.consume c (p.raw c depth)) (p.raw c depth) (fun _ => v)) =
      eval (run (p.lower c).defs depth) (fun _ => v) ((p.decl i).part.lower p.fuel c)
    cases h : (p.decl i).part with
    | scalar x =>
      rw [h] at calls
      exact eval_congr _ _ _ x calls
    | producer r t =>
      rw [h] at same calls ty
      exact t.evaluation ty _ _ _ _ _ calls same

end Package

end Fresh.Interval.UnionFlow.Tail
