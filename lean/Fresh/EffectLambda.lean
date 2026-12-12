import Fresh.EffectPlan

/-! A higher-order parameter introduces a fresh paired boundary.
    The syntax distinguishes strict parameters from actions. -/
namespace Fresh.Effect.Plan
variable {Γ : List Shape} {a b c : Shape}

def region (m : Permission) (x : Plan Γ a) : Plan Γ a where
  sites := x.sites+1
  lower := .region m x.lower
  infer s z δ := x.infer (nested s) (z.entered (s 0) m) δ
  sound {_} s z {_ _} h := by
    have ok := x.sound (nested s) (z.entered (s 0) m) h
    rw [Place.zone_entered] at ok
    exact ok

def fn (body : Plan (a :: Γ) b) : Plan Γ (.plain a b) where
  sites := body.sites
  lower := .fn body.lower
  infer s z δ := pureVal (a := .plain a b) fun x => body.infer s z (δ.put (pureVal x))
  sound {_} s z {_ _} h := fun _ _ m => body.sound s z (h.value m)

def consumer (body : Plan (a :: Γ) b) : Plan Γ (.handler a b) where
  sites := body.sites
  lower := .consumer body.lower
  infer s z δ := pureVal (a := .handler a b) fun x => body.infer s z (δ.put x)
  sound {_} s z {_ _} h := fun _ _ m => body.sound s z (h.put m)

def call (f : Plan Γ (.handler a b)) (x : Plan Γ a) : Plan Γ b where
  sites := f.sites + x.sites
  lower := .call f.lower x.lower
  infer s z δ := seqRows (f.infer (left s) z δ) fun g => g (x.infer (right s) z δ)
  sound {_} _ z {_ _} h := (f.sound _ z h).seq fun _ g => g _ _ (x.sound _ z h)

def pipe (x : Plan Γ a) (f : Plan Γ (.plain a b)) : Plan Γ b where
  sites := x.sites + f.sites
  lower := .pipe x.lower f.lower
  infer s z δ := seqRows (f.infer (right s) z δ) fun g => seqRows (x.infer (left s) z δ) g
  sound {_} _ z {_ _} h := (f.sound _ z h).seq fun _ g => (x.sound _ z h).seq (g _)

def pass (use : Plan Γ (.plain (.handler a b) c)) (f : Plan Γ (.plain a b)) : Plan Γ c where
  sites := use.sites + f.sites
  lower := .pass use.lower f.lower
  infer s z δ := seqRows (use.infer (left s) z δ) fun h =>
    seqRows (f.infer (right s) z δ) fun g => h (fun x => seqRows x g)
  sound {_} _ z {_ _} h := (use.sound _ z h).seq fun _ u =>
    (f.sound _ z h).seq fun _ g => u _ _ (force_bound g)

def handle (k : Key) (pat : Pattern) (x : Plan Γ a)
    (arm : Plan (.atom :: .plain .atom a :: Γ) a) : Plan Γ a where
  sites := x.sites + arm.sites
  lower := .handle k pat.matchesPayload x.lower arm.lower
  infer s z δ :=
    let t := x.infer (left s) z δ
    let resume := pureVal (a := .plain .atom a) (fun _ => t)
    let payload := pureVal (a := .atom) (n := _) ()
    handled z k pat t (arm.infer (right s) z ((δ.put resume).put payload))
  sound {_} s z {_ _} h := by
    apply (x.sound (left s) z h).handle z k pat
    intro payload resume ok
    apply arm.sound
    apply Related.value _ (a := .atom) trivial
    apply h.value
    exact fun _ _ _ => ok _

end Fresh.Effect.Plan
