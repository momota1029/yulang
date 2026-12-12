import Fresh.EffectPayloadPlan

namespace Fresh.Effect.Payload.Program
variable {Γ : List Shape} {a b c : Shape}

def region (m : Permission) (x : Program Γ a) : Program Γ a where
  core := .region m x.core
  check d w s z δ := x.check d w (nested s) (z.entered (s (0 : Fin (x.core.sites+1))) m) δ
  exactTypes {_ _ _} w s z {_ _} h := x.exactTypes w (nested s) (z.entered (s (0 : Fin (x.core.sites+1))) m) h
  safe {_ _ _} w s z {_ _ _} h := by
    have valid := x.safe w (nested s) (z.entered (s (0 : Fin (x.core.sites+1))) m) h
    rw [Place.zone_entered] at valid
    exact valid

def fn (body : Program (a :: Γ) b) : Program Γ (.plain a b) where
  core := .fn body.core
  check d w s z δ := pureT (a := .plain a b) fun x => body.check d w s z (δ.put (pureT x))
  exactTypes {_ _ _} w s z {_ _} h := .pure fun _ _ m => body.exactTypes w s z (h.put (.pure m))
  safe {_ _ _} w s z {_ _ _} h := .pure fun _ _ _ m => body.safe w s z (h.value m)

def consumer (body : Program (a :: Γ) b) : Program Γ (.handler a b) where
  core := .consumer body.core
  check d w s z δ := pureT (a := .handler a b) fun x => body.check d w s z (δ.put x)
  exactTypes {_ _ _} w s z {_ _} h := .pure fun _ _ m => body.exactTypes w s z (h.put m)
  safe {_ _ _} w s z {_ _ _} h := .pure fun _ _ _ m => body.safe w s z (h.put m)

def call (f : Program Γ (.handler a b)) (x : Program Γ a) : Program Γ b where
  core := .call f.core x.core
  check d w s z δ := seqT (f.check d w (left s) z δ) fun g => g (x.check d w (right s) z δ)
  exactTypes {_ _ _} w _ z {_ _} h := by
    apply (f.exactTypes w _ z h).seq
    exact (f.exactTypes w _ z h).2 _ _ (x.exactTypes w _ z h)
  safe {_ _ _} w _ z {_ _ _} h := (f.safe w _ z h).seq fun _ m => m _ _ _ (x.safe w _ z h)

def pipe (x : Program Γ a) (f : Program Γ (.plain a b)) : Program Γ b where
  core := .pipe x.core f.core
  check d w s z δ := seqT (f.check d w (right s) z δ) fun g => seqT (x.check d w (left s) z δ) g
  exactTypes {_ _ _} w _ z {_ _} h := by
    apply (f.exactTypes w _ z h).seq
    apply (x.exactTypes w _ z h).seq
    exact (f.exactTypes w _ z h).2 _ _ (x.exactTypes w _ z h).2
  safe {_ _ _} w _ z {_ _ _} h := (f.safe w _ z h).seq fun _ m =>
    (x.safe w _ z h).seq fun _ l => m _ _ _ l

def pass (use : Program Γ (.plain (.handler a b) c))
    (f : Program Γ (.plain a b)) : Program Γ c where
  core := .pass use.core f.core
  check d w s z δ := seqT (use.check d w (left s) z δ) fun h =>
    seqT (f.check d w (right s) z δ) fun g => h (fun x => seqT x g)
  exactTypes {_ _ _} w _ z {_ _} h := by
    apply (use.exactTypes w _ z h).seq
    apply (f.exactTypes w _ z h).seq
    apply (use.exactTypes w _ z h).2
    intro x y eq
    exact Agrees.seq eq ((f.exactTypes w _ z h).2 _ _ eq.2)
  safe {_ _ _} w _ z {_ _ _} h := (use.safe w _ z h).seq fun _ m =>
    (f.safe w _ z h).seq fun _ l => m _ _ _ (live_force l)

def handle (k : Key) (pat : Pattern) (x : Program Γ a)
    (arm : Program (.atom :: .plain .atom a :: Γ) a) : Program Γ a where
  core := .handle k pat x.core arm.core
  check d w s z δ :=
    let t := x.check d w (left s) z δ
    caught w z k t (arm.check d w (right s) z (armCtx δ t))
  exactTypes {_ _ _} w _ z {_ _} h :=
    caught_exact w z k (x.exactTypes w _ z h)
      (arm.exactTypes w _ z (h.arm (x.exactTypes w _ z h)))
  safe {_ _ _} w _ z {_ _ _} h := by
    apply (x.safe w _ z h).catchArm z k pat
    intro i resume m
    apply arm.safe
    apply Tracks.value _ (a := .atom) (by simp [Live,ground,Interval.Named.eval,Interval.Center.Le])
    apply h.value
    exact fun _ _ _ _ => m _

end Fresh.Effect.Payload.Program
