import Fresh.UnionTailTyping

/-! A producer can return a pending computation through any number of
    calls. Only a value consumer runs it. Neither the continuation nor
    the handler budget is duplicated when a tail call forwards it. -/
namespace Fresh.Interval.UnionFlow.Tail
open Fresh.Effect.Branch (Term Summary)
open Fresh.Effect.Branch.Method.Mixed (Pick)
variable {n : Nat}

inductive Pending (n : Nat) where
  | done (out : Outcome)
  | suspended (code : Term n)

def force (fuel : Nat) (hs : List (Pick n)) : Pending n → Outcome
  | .done out => out
  | .suspended t =>
      Payload.reference ⟨n,Fresh.Effect.Branch.Machine.emit (wrap hs t),fuel⟩

def Pending.extend (fs : Frames n) (ks : List Nat) : Pending n → Pending n
  | .done out => .done out
  | .suspended t => .suspended (plug fs ks t)

theorem Pending.composition (fs : Frames n) (ks post : List Nat) (x : Pending n) :
    (x.extend fs post).extend fs ks = x.extend fs (post ++ ks) := by
  cases x <;> simp [extend,plug_append]

abbrev Producer (n : Nat) := Nat → Value → Pending n

def Tree.expose (fs : Frames n) (f : Runner) (forward : Producer n) (s : Store) : Tree n → Pending n
  | .leaf _ t => .suspended t
  | .jump _ i arg post => match eval f s arg with
    | .ok v => (forward i v).extend fs post
    | other => .done other
  | .split _ c a b => match eval f s c with
    | .ok (.bit true) => a.expose fs f forward s
    | .ok (.bit false) => b.expose fs f forward s
    | .ok _ => .done .stuck
    | other => .done other

def Part.expose (fs : Frames n) (f : Runner) (forward : Producer n) (s : Store) : Part n → Pending n
  | .scalar x => .done (eval f s x)
  | .dispatch a => .done (a.val.run f s a.val.input)
  | .producer _ t _ => t.expose fs f forward s

def Part.handlers (c : Choices n) (t : Part n) : List (Pick n) :=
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
  | ascribe _ _ _ ih => exact ih _ eq
  | cover _ _ _ ih => exact ih _ (List.forall_mem_append.mp eq).2
  | index _ _ _ ih | display _ _ ih | abort _ _ ih => rw [eval,eval,ih _ eq]
  | branch _ _ _ _ ic ia ib =>
    obtain ⟨ca,h⟩ := List.forall_mem_append.mp eq
    obtain ⟨c,l⟩ := List.forall_mem_append.mp ca
    rw [eval,eval,ic _ c,ia _ l,ib _ h]

theorem Tree.evaluation (t : Tree n) {hs fs ks use env ns} (ty : t.Check hs fs ks use env ns)
    (fuel) (f g : Runner) (forward : Producer n) (s : Store)
    (calls : ∀ i ∈ t.targets, f i = g i)
    (same : ∀ e ∈ t.links, ∀ v,
      force fuel hs ((forward e.1 v).extend fs (e.2 ++ ks)) = f e.1 v) :
    force fuel hs ((t.expose fs f forward s).extend fs ks) = eval g s (t.lower fuel hs fs ks) := by
  induction t with
  | leaf x t =>
    obtain ⟨out,h,_⟩ := ty
    have ok := ((wrap hs (plug fs ks t)).exact ..).mpr h
    simp only [expose,Pending.extend,force,lower,eval,Action.eval,Action.emit,Action.prepare,
      Action.fromInput,ActionInput.lower,Fresh.Effect.Branch.Method.Source.lower,ok,Option.map_some,Option.getD_some]
  | jump x i a post =>
    obtain ⟨h,m⟩ := List.forall_mem_cons.mp calls
    rw [expose,lower,eval,eval_congr f g _ a m]
    cases eval g s a with
    | ok v =>
      simp only [Pending.composition]
      exact (same (i,post) (.head _) v).trans (congrFun h v)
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

theorem Part.evaluation (t : Part n) {c fs use env ns} (ty : t.Check c fs use env ns)
    (fuel) (f g : Runner) (forward : Producer n) (s : Store)
    (calls : ∀ i ∈ t.targets, f i = g i)
    (same : ∀ e ∈ t.links, ∀ v,
      force fuel (t.handlers c) ((forward e.1 v).extend fs (e.2 ++ t.stack)) = f e.1 v) :
    force fuel (t.handlers c) ((t.expose fs f forward s).extend fs t.stack) =
      eval g s (t.lower fuel c fs) := by
  cases t with
  | scalar x => exact eval_congr _ _ _ x calls
  | dispatch a => exact (a.runs _ _).symm.trans (eval_congr _ _ _ a.code calls)
  | producer _ t _ => exact t.evaluation ty _ _ _ _ _ calls same

namespace Package
variable (p : Package n)

def consume (c : Choices n) (forward : Producer n) : Runner := fun i v =>
  force p.fuel ((p.decl i).part.handlers c) ((forward i v).extend p.frames (p.decl i).part.stack)

def raw (p : Package n) (c : Choices n) : Nat → Producer n
  | 0 => fun _ _ => .done .timeout
  | depth+1 => fun i v =>
    let f := p.raw c depth
    (p.decl i).part.expose p.frames (p.consume c f) f (fun _ => v)

def reference (c : Choices n) (depth) := p.consume c (p.raw c depth)

theorem simulation {c rel} (ok : p.Scoped) (closed : p.Closed)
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
    have same : ∀ e ∈ (p.decl i).part.links, ∀ w,
        force p.fuel ((p.decl i).part.handlers c)
          ((p.raw c depth e.1 w).extend p.frames (e.2 ++ (p.decl i).part.stack)) =
          p.consume c (p.raw c depth) e.1 w := by
      intro e hit w
      have edge : e.1 ∈ (p.decl i).part.edges := List.mem_map.mpr ⟨_,hit,rfl⟩
      simp only [consume,Part.handlers,ok.1 i m _ edge,ok.2.2.1 i m e hit]
    change force p.fuel ((p.decl i).part.handlers c)
        (((p.decl i).part.expose p.frames (p.consume c (p.raw c depth)) (p.raw c depth)
          (fun _ => v)).extend p.frames (p.decl i).part.stack) =
      eval (run (p.lower c).defs depth) (fun _ => v) ((p.decl i).part.lower p.fuel c p.frames)
    exact Part.evaluation _ ty _ _ _ _ _ calls same

end Package

end Fresh.Interval.UnionFlow.Tail
