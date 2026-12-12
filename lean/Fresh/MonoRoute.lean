import Fresh.EffectLinkConservative

/-! A route assigns a signature to each occurrence of an exported
    call. Agreement on inputs admitted at that occurrence preserves
    the entire computation tree, including all possible resumptions. -/
namespace Fresh.Effect.Branch.Regular.Nested.Args.Source.Link
open Defaults Yulang Fresh.Interval

variable {k : Nat} {S : Type} {fs : Functions}

def Uses.specialize (impl : Nat → Signature → Value → Outcome Value)
    (env : Store) (frame : Frame) : Uses fs → Route → Tree (Option Returned)
  | .result i, [] => .lift ((frame i).map some)
  | .result _, _ :: _ => .fail
  | .letVal x rhs b, r => (Tree.lift (rhs.run (store frame))).bind fun w =>
      b.specialize impl env (save frame x (.scalar w)) r
  | .call x i args b, r => ((fs.get i).invoke env (store frame) args).bind fun ret =>
      b.specialize impl env (save frame x ret) r
  | .apply x fn arg b, r =>
    (Tree.lift (do
      let f ← frame fn
      let w ← arg.run (store frame)
      f.apply w)).bind fun next => b.specialize impl env (save frame x next) r
  | .invoke _ _ _ _, [] => .fail
  | .invoke x i arg b, (j,sig) :: r =>
    if i = j then
      (Tree.lift (arg.run (store frame))).bind fun w =>
        match impl i sig w with
        | .timeout => .done none
        | .stuck => .fail
        | .ok v => b.specialize impl env (save frame x (.scalar v)) r
    else .fail

theorem bind_safe_eq {A B : Type} {t : Tree A} {row post} {f g : A → Tree B}
    (safe : Tree.Safe row post t) (eq : ∀ x, post x → f x = g x) :
    t.bind f = t.bind g := by
  induction t with
  | fail => rfl
  | done a => exact eq a safe
  | request o i k ih => exact congrArg (Tree.request o i) (funext fun x => ih x (safe.2 x))

theorem Uses.specialize_eq {p ρ Γ tag} {m : Graph 0 S} {v : Ref k → S}
    {rows s} {b : Uses fs} {a z orig env frame r}
    {impl : Nat → Signature → Value → Outcome Value}
    (mem : r ∈ b.routes) (allowed : Allows p ρ r)
    (model : Poly.Models (b.compile Γ tag s a r) rows m v z) (u : Unique a)
    (contract : Implements p ρ orig)
    (agree : ∀ i sig, (i,sig) ∈ r → ∀ w, sig.arg.Accepts w → impl i sig w = orig i w)
    (ok : Proper (order m v)) (base : ∀ ns, BaseScope ns Γ)
    (cap : Valid (order m v) Γ env) (aligned : Poly.Aligned (order m v) s frame) :
    b.specialize impl env frame r = b.run orig env frame := by
  induction b generalizing s frame r with
  | result i =>
    have eq : r = [] := List.mem_singleton.mp mem
    subst r
    rfl
  | letVal x rhs b ih =>
    rw [compile,Poly.before_exact] at model
    obtain ⟨t,h,rest⟩ := model
    obtain ⟨w,eq,ty⟩ := rhs.safe ok (Poly.ctx_valid aligned) ((Term.exact ..).mp h)
    rw [specialize,run,eq]
    exact ih mem allowed rest u agree
      (Poly.save_aligned (entry := Poly.plain t) (r := .scalar w) aligned ⟨rfl,ty⟩)
  | apply x fn arg b ih =>
    rw [compile,Poly.before_exact] at model
    obtain ⟨entry,h,rest⟩ := model
    obtain ⟨g,hit,t,typed,⟨z',n⟩,⟨left,app,eq⟩,rfl⟩ := (Poly.step_exact ..).mp h
    change n = _ at eq
    subst n
    obtain ⟨f,get,member⟩ := aligned _ _ hit
    obtain ⟨w,argEq,ty⟩ := arg.safe ok (Poly.ctx_valid aligned) typed
    obtain ⟨next,applied,nextTy⟩ := member.resume ok left app ty
    simp only [specialize,run,get,argEq,Option.bind_eq_bind,Option.bind_some,applied]
    exact ih mem allowed rest u agree
      (Poly.save_aligned (entry := ⟨g.nodes,_⟩) aligned nextTy)
  | call x i args b ih =>
    have uniq : Unique (a : Slots k ((fs.get i).erase.count + b.count)) := u
    simp only [compile,Poly.join_exact a uniq _ _
      (fun _ h => (fs.get i).erase.owned _ _ _ _ _ h) (fun _ => b.owns _ _ _ _ _)] at model
    obtain ⟨l,h,sat,rest⟩ := model
    have call := ((fs.get i).erase.instantiate ..).mp ⟨l,h,sat,rfl⟩
    have firstSafe := Joint.invoke_safe call uniq.split.1 base cap (Poly.ctx_valid aligned)
    rw [specialize,run]
    apply bind_safe_eq firstSafe.safe
    intro ret ty
    exact ih mem allowed rest uniq.split.2 agree (Poly.save_aligned aligned ty)
  | invoke x i arg b ih =>
    obtain ⟨sig,tail,hit,rfl⟩ := (invoke_routes ..).mp mem
    obtain ⟨admitted,admissible⟩ := (allows_cons ..).mp allowed
    rw [compile,Poly.before_exact] at model
    obtain ⟨_,h,rest⟩ := model
    obtain ⟨t,typed,sub⟩ := (argument_exact ..).mp h
    obtain ⟨w,eq,ty⟩ := arg.safe ok (Poly.ctx_valid aligned) typed
    have input := (sig.arg.accepts_iff ok w).mpr (ok.up sub ty)
    have safe := contract i sig admitted w input
    have same := agree i sig (.head _) w input
    simp only [specialize,run,eq,Tree.lift,Tree.bind,↓reduceIte,same]
    cases hImpl : orig i w with
    | timeout => rfl
    | stuck => rfl
    | ok w' =>
      rw [hImpl] at safe
      have output := (sig.out.accepts_iff ok w').mp safe
      exact ih hit admissible rest u (fun j s inTail => agree j s (.tail _ inTail))
        (Poly.save_aligned (entry := Poly.plain sig.out.ref)
          (r := .scalar w') aligned ⟨rfl,output⟩)

namespace Block
variable (e : Block) {r : Result e.size}
    {orig : Nat → Value → Outcome Value} {impl : Nat → Signature → Value → Outcome Value}

/-- Retain the route from this particular inference result rather
    than obtaining a fresh existential route from the source typing. -/
theorem specialize_at (hit : r ∈ e.infer) {ρ} (off : r.Offers ρ)
    (ok : e.Respects ρ orig)
    (agree : ∀ i sig, (i,sig) ∈ r.route → ∀ w, sig.arg.Accepts w → impl i sig w = orig i w) :
    e.body.specialize impl e.captured (Poly.frame e.captured) r.route = e.run orig := by
  obtain ⟨_,mem,⟨q,b,i⟩,_,_⟩ := (e.inferred _).mp hit
  obtain ⟨valid,allowed⟩ := (captures hit ρ).mp off
  have model := q.sound i (fun _ : Unit => .bottom) (fun _ => .bottom)
  have combined : Poly.Models (e.lower r.route) _ _ _ ⟨q.focus,r.report.remaining⟩ :=
    ⟨q,b,rfl,model⟩
  simp only [lower,Poly.join_exact (n := space e.fns) (j := e.body.count) _ (unique _) _ _
      (fun _ h => declare_owned ((Poly.staged ..).mp h)) (fun _ => e.body.owns _ _ _ _ _),
      Poly.staged] at combined
  obtain ⟨l,left,decl,rest⟩ := combined
  have u : Unique (first (m := space e.fns) (l := e.body.count) (fresh e.count)) :=
    (unique _).split.1
  have bare := ((declare_exact _ _ _ u ..).mp ⟨l,left,decl⟩).bare
  have properLe := proper bare
  exact Uses.specialize_eq mem allowed rest (unique _).split.2
    (ok _ (resolved hit) valid) agree properLe (fun _ => Poly.frozen_base _)
    (Poly.frozen_valid properLe _) (Poly.initial_aligned properLe _)

theorem specialize_eq (hit : r ∈ e.infer) (ok : e.Respects r.witness orig)
    (agree : ∀ i sig, (i,sig) ∈ r.route → ∀ w, sig.arg.Accepts w → impl i sig w = orig i w) :
    e.body.specialize impl e.captured (Poly.frame e.captured) r.route = e.run orig :=
  e.specialize_at hit (e.witnessed hit) ok agree

end Block
end Fresh.Effect.Branch.Regular.Nested.Args.Source.Link
