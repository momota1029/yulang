import Fresh.EffectPayloadExact

/-! Runtime meaning of value types. A suspended argument is checked
    when forced. The continuation of a read is typed for every reply
    satisfying that read's demand. -/
namespace Fresh.Effect.Payload
open Interval
variable {n : Nat} (w : World n) (v : Center.Declarations) (ρ : Substitution)

def Live : (a : Shape) → Types (ground v ρ) a → Abstract n a → Val n a → Prop
  | .atom, p, _, x => p (w.ty x)
  | .pair a b, p, e, x => Live a p.1 e.1 x.1 ∧ Live b p.2 e.2 x.2
  | .plain a b, f, g, h => ∀ p e x, Live a p e x → (f p).1 →
      w.cell.Client (g e).1 w.pos w.unit w.ty v ρ (Live b (f p).2 (g e).2) (Echo.relay w.target (h x))
  | .handler a b, f, g, h => ∀ p e x,
      (p.1 → w.cell.Client e.1 w.pos w.unit w.ty v ρ (Live a p.2 e.2) (Echo.relay w.target x)) →
      (f p).1 → w.cell.Client (g e).1 w.pos w.unit w.ty v ρ (Live b (f p).2 (g e).2) (Echo.relay w.target (h x))

variable {v ρ w} {Γ : List Shape} {a b : Shape}

def Certified (w : World n) (x : Result (ground v ρ) a) (e : Estimate n a) (t : Run n a) :=
  x.1 → w.cell.Client e.1 w.pos w.unit w.ty v ρ (Live w v ρ a x.2 e.2) (Echo.relay w.target t)

def Tracks (w : World n) (δ : Context (ground v ρ) Γ) (η : Facts n Γ) (σ : Env n Γ) :=
  ∀ a i, Certified w (δ a i) (η a i) (σ a i)

theorem Certified.pure {p : Types (ground v ρ) a} {e : Abstract n a} {x : Val n a}
    (h : Live w v ρ a p e x) : Certified w (pureT p) (pureVal e) (.ret x) :=
  fun _ => by erw [Echo.done]; exact .ret h

theorem Tracks.put {δ : Context (ground v ρ) Γ} {η : Facts n Γ} {σ : Env n Γ}
    (env : Tracks w δ η σ) {x : Result (ground v ρ) a} {e : Estimate n a} {t : Run n a}
    (h : Certified w x e t) : Tracks w (δ.put x) (η.put e) (σ.put t) := by
  intro _ i
  cases i with
  | here => exact h
  | next j => exact env _ j

theorem Tracks.value {δ : Context (ground v ρ) Γ} {η : Facts n Γ} {σ : Env n Γ}
    (env : Tracks w δ η σ) {p : Types (ground v ρ) a} {e : Abstract n a} {x : Val n a}
    (h : Live w v ρ a p e x) : Tracks w (δ.put (pureT p)) (η.put (pureVal e)) (σ.put (.ret x)) :=
  env.put (.pure h)

theorem Certified.seq {x : Result (ground v ρ) a} {e : Estimate n a} {t : Run n a}
    {f : Types (ground v ρ) a → Result (ground v ρ) b}
    {g : Abstract n a → Estimate n b} {r : Val n a → Run n b}
    (h : Certified w x e t)
    (step : ∀ i, Live w v ρ a x.2 e.2 i → Certified w (f x.2) (g e.2) (r i)) :
    Certified w (seqT x f) (seqRows e g) (t.bind r) :=
  fun ok => by
    rw [Echo.seq]
    exact (h ok.1).bind (fun i hi => step i hi ok.2)

theorem live_union (a : Shape) {l r : Types (ground v ρ) a}
    {p q : Abstract n a} {x : Val n a} (ok : Live w v ρ a l p x ∨ Live w v ρ a r q x) :
    Live w v ρ a (unionT (ground v ρ) a l r) (combine a p q) x := by
  induction a with
  | atom => exact ok
  | pair _ _ first second =>
    exact ⟨first (ok.imp And.left And.left),second (ok.imp And.right And.right)⟩
  | plain _ _ _ ih | handler _ _ _ ih =>
    intro y e k m cond
    rcases ok with h | h
    · exact ((h y e k m cond.1).left _).mono (fun _ => id) (fun _ _ => id)
        (fun _ valid => ih (.inl valid))
    · exact ((h y e k m cond.2).right _).mono (fun _ => id) (fun _ _ => id)
        (fun _ valid => ih (.inr valid))

theorem Certified.branch {l r : Result (ground v ρ) a} {p q : Estimate n a} {x y : Run n a}
    (hx : Certified w l p x) (hy : Certified w r q y) (test : Bool) :
    Certified w (bothT l r) (Plan.alternatives p q) (if test then x else y) := by
  intro ok
  cases test
  · exact ((hy ok.2).right _).mono (fun _ => id) (fun _ _ => id)
      (fun _ h => live_union a (.inr h))
  · exact ((hx ok.1).left _).mono (fun _ => id) (fun _ _ => id)
      (fun _ h => live_union a (.inl h))

theorem Certified.catchArm {l r : Result (ground v ρ) a} {p q : Estimate n a}
    {x : Run n a} (hx : Certified w l p x) (z : Place n) (k : Key) (pat : Pattern)
    (arm : Nat → (Nat → Run n a) → Run n a)
    (ha : ∀ i resume, (∀ y, Certified w l p (resume y)) → Certified w r q (arm i resume)) :
    Certified w (caught w z k l r) (handled z k pat p q)
      (x.handle (origin z.zone k) pat.matchesPayload .ret arm) := by
  unfold caught
  split
  · rename_i visible
    intro ok
    apply Echo.handle (hx ok.1) z k pat visible.1.1 visible.1.2 visible.2
      (fun _ h => live_union _ (.inl h)) arm
    intro i resume h
    exact (ha i resume (fun y _ => h y) ok.2).mono (fun _ => id) (fun _ _ => id)
      (fun _ m => live_union _ (.inr m))
  · exact fun bad => False.elim bad

theorem World.reaches (w : World n) (p : Place n) (k : Request) (key : Key)
    (same : origin p.zone k.key = origin w.pos.zone key)
    (parent : key.parent = w.cell.parent) (t) (args : k.args = [t]) :
    w.cell.Reaches (Groups.one p k) w.pos key t := by
  have eq : k.parent = w.cell.parent :=
    (congrArg (fun o => o.key.parent) same).trans parent
  refine ⟨⟨k.args,k.op,p k.parent⟩,?_,?_,?_⟩
  · simp [Groups.one,← eq]
  · rw [← same,← eq]; rfl
  · simp [args,w.first]

theorem request_sound (z : Place n) (k : Request)
    {x : Types (ground v ρ) .atom} {i} (ok : x (w.ty i)) :
    Certified (a := .atom) w (request (ground v ρ) w z k x)
      (Groups.one z k,()) (.ask (origin z.zone k.key) i .ret) := by
  unfold request
  split
  · rename_i hit
    split
    · rename_i t args
      rw [hit]
      intro cond
      erw [Echo.miss w.separate.1]
      refine .write (w.reaches z k _ hit rfl t args) (cond _ ok) ?_
      erw [Echo.done]
      apply Cell.Client.ret
      change Center.Le v (w.ty w.unit) (Named.eval ρ (token w.kind w.unit w.unit))
      rw [token_eval]
      exact Center.refl _ _
    · exact fun bad => False.elim bad
  · rename_i miss
    split
    · rename_i hit
      split
      · rename_i t args
        rw [hit]
        intro _
        erw [Echo.miss w.separate.2]
        exact .read (w.reaches z k _ hit rfl t args) (fun _ le => by erw [Echo.done]; exact .ret le)
      · exact fun bad => False.elim bad
    · rename_i miss'
      split
      · rename_i eq
        intro _
        erw [Echo.hit eq,Echo.done]
        exact .ret ok
      · rename_i ne
        intro _
        erw [Echo.miss ne]
        exact .other ((Groups.one_exact ..).mpr rfl) miss miss'
          (fun _ => by erw [Echo.done]; exact .ret (by simp [Live,ground,Named.eval,Center.Le]))

theorem live_force {f : Types (ground v ρ) (.plain a b)}
    {g : Abstract n (.plain a b)} {h : Val n (.plain a b)}
    (hf : Live w v ρ (.plain a b) f g h) :
    Live w v ρ (.handler a b) (fun x => seqT x f) (fun x => seqRows x g) (force h) :=
  fun _ _ _ ok => Certified.seq ok (fun _ m => hf _ _ _ m)

end Fresh.Effect.Payload
