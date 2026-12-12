import Fresh.Bound

namespace Fresh.Refine

/-- Only a missing constructor can be forced. A rigid any cannot change. -/
inductive Shape where
  | atom (b : Base)
  | field (label : String)
  | arr
  deriving Repr

def Shape.matches (s : Shape) (x : Input) : Prop :=
  match s, x with
  | .atom b, .atom c => b = c
  | .field l, .field k _ => l = k
  | .arr, .arr .. => True
  | _, _ => False

inductive Issue where
  | clash
  | need (slot : Nat) (shape : Shape)
  deriving Repr

def Issue.required (σ : Assignment) : Issue → Prop
  | .clash => False
  | .need n s => s.matches (σ n)

abbrev Check := Except Issue

def blank : Assignment := fun _ => .any

/-- An unknown can occur anywhere within a partially determined input. -/
inductive I where
  | hole (n : Nat)
  | any
  | atom (b : Base)
  | field (k : String) (x : I)
  | arr (x y : I)
  deriving Repr

def I.read (σ : Assignment) : I → Input
  | .hole n => σ n
  | .any => .any
  | .atom b => .atom b
  | .field k x => .field k (x.read σ)
  | .arr x y => .arr (x.read σ) (y.read σ)

def I.rigid : Input → I
  | .any => .any
  | .atom b => .atom b
  | .field l a => .field l (rigid a)
  | .arr a b => .arr (rigid a) (rigid b)

@[simp] theorem I.read_rigid (σ x) : (I.rigid x).read σ = x := by
  induction x <;> simp_all [rigid, read]

inductive T where
  | hole (n : Nat)
  | top
  | never
  | atom (b : Base)
  | field (k : String) (x : T)
  | arr (x : I) (y : T)
  | join (x y : T)

def T.read (σ : Assignment) : T → Ty
  | .hole n => (σ n).ty
  | .top => .top
  | .never => .never
  | .atom b => .atom b
  | .field k x => .field k (x.read σ)
  | .arr a b => .arr (a.read σ) (b.read σ)
  | .join a b => .join (a.read σ) (b.read σ)

def T.rigid : Ty → T
  | .top => .top
  | .never => .never
  | .atom b => .atom b
  | .field k x => .field k (rigid x)
  | .arr a b => .arr (I.rigid a) (rigid b)
  | .join a b => .join (rigid a) (rigid b)

@[simp] theorem T.read_rigid (σ t) : (T.rigid t).read σ = t := by
  induction t <;> simp_all [rigid, read]

def I.asType : I → T
  | .hole n => .hole n
  | .any => .top
  | .atom b => .atom b
  | .field l x => .field l x.asType
  | .arr a b => .arr a b.asType

@[simp] theorem I.read_asType (σ) (x : I) : x.asType.read σ = (x.read σ).ty := by
  induction x <;> simp_all [asType, T.read, read, Input.ty]

theorem I.asType_size (x) : sizeOf (I.asType x) = sizeOf x := by
  induction x <;> simp_all [asType]

def Reflects {α β} (read : Assignment → α → β) (r : Check α) (σ : Assignment) (y : β) :=
  match r with
  | .error e => e.required σ
  | .ok x => read σ x = y

/-- A result is exact with all holes set to any. Under every other assignment
    successful concrete checks must agree with it or satisfy the reported need. -/
structure Sim {α β} (read : Assignment → α → β) (r : Check α)
    (f : Assignment → Option β) : Prop where
  base : f blank = r.toOption.map (read blank)
  necessary : ∀ σ y, f σ = some y → Reflects read r σ y

variable {α β γ δ : Type} {read : Assignment → α → β} {read' : Assignment → γ → δ}
    {r : Check α} {f : Assignment → Option β}

theorem Sim.ret (x : α) : Sim read (.ok x) (fun σ => some (read σ x)) :=
  ⟨rfl, fun _ _ h => Option.some.inj h⟩

theorem Sim.fail : Sim read (.error .clash) (fun _ => none) :=
  ⟨rfl, fun _ _ h => by contradiction⟩

theorem Sim.bind (h : Sim read r f) {step : α → Check γ} {g : Assignment → β → Option δ}
    (k : ∀ x, Sim read' (step x) (fun σ => g σ (read σ x))) :
    Sim read' (r.bind step) (fun σ => (f σ).bind (g σ)) := by
  constructor
  · rw [h.base]
    cases r with
    | error => rfl
    | ok x => exact (k x).base
  · intro σ y hy
    obtain ⟨z, hz, he⟩ := Option.bind_eq_some_iff.mp hy
    have fact := h.necessary σ z hz
    cases r with
    | error => exact fact
    | ok x =>
      change read σ x = z at fact
      subst z
      exact (k x).necessary σ y he

def ensure (b : Bool) : Option Unit := if b then some () else none

theorem ensure_ok (b : Bool) (y : Unit) : ensure b = some y ↔ b = true := by
  cases b <;> cases y <;> simp [ensure]

abbrev Checks (r : Check Unit) (b : Assignment → Bool) :=
  Sim (fun _ x => x) r (fun σ => ensure (b σ))

theorem both {r q : Check Unit} {a b : Assignment → Bool} (x : Checks r a) (y : Checks q b) :
    Checks (r.bind fun _ => q) (fun σ => a σ && b σ) := by
  have he : (fun σ => ensure (a σ && b σ)) =
      (fun σ => (ensure (a σ)).bind (fun _ => ensure (b σ))) := by
    funext σ
    cases a σ <;> rfl
  unfold Checks
  rw [he]
  exact x.bind (g := fun σ _ => ensure (b σ)) (fun _ => y)

def compare (t : T) (i : I) : Check Unit :=
  match t, i with
  | .never, _ | _, .any | _, .hole _ => .ok ()
  | .join a b, d => (compare a d).bind fun _ => compare b d
  | .hole n, .atom b => .error (.need n (.atom b))
  | .hole n, .field k _ => .error (.need n (.field k))
  | .hole n, .arr .. => .error (.need n .arr)
  | .atom a, .atom b => if a = b then .ok () else .error .clash
  | .field k a, .field l b => if k = l then compare a b else .error .clash
  | .arr a b, .arr c d => (compare c.asType a).bind fun _ => compare b d
  | _, _ => .error .clash
termination_by sizeOf t + sizeOf i
decreasing_by all_goals simp [I.asType_size] <;> omega

theorem checks_true : Checks (.ok ()) (fun _ => true) := Sim.ret ()
theorem checks_false : Checks (.error .clash) (fun _ => false) := Sim.fail

theorem compare_correct (t : T) (i : I) :
    Checks (compare t i) (fun σ => accepts (t.read σ) (i.read σ).test) := by
  induction t, i using compare.induct <;> rw [compare]
  all_goals try simp only [I.read, T.read, Input.test, accepts, any_ok]
  all_goals try exact checks_true
  all_goals try exact checks_false
  all_goals try assumption
  case case3 =>
    constructor
    · simp [blank, Input.test, any_ok, ensure, Except.toOption]
    · intro σ y _; cases y; rfl
  case case4 => exact both (by assumption) (by assumption)
  case case5 n b =>
    constructor
    · simp [blank, Input.ty, accepts, ensure, Except.toOption]
    · intro σ y h
      cases he : σ n <;> simp [Reflects, Issue.required, he, Shape.matches, Input.ty, ensure_ok, accepts] at h ⊢
      exact h.symm
  case case6 n k x =>
    constructor
    · simp [blank, Input.ty, accepts, ensure, Except.toOption]
    · intro σ y h
      cases he : σ n <;> simp [Reflects, Issue.required, he, Shape.matches, Input.ty, ensure_ok, accepts] at h ⊢
      exact h.1.symm
  case case7 n x y =>
    constructor
    · simp [blank, Input.ty, accepts, ensure, Except.toOption]
    · intro σ y h
      cases he : σ n <;> simp [Reflects, Issue.required, he, Shape.matches, Input.ty, ensure_ok, accepts] at h ⊢
  case case9 => simp_all; exact checks_false
  case case11 => simp_all; exact checks_false
  case case12 a b c d p q =>
    simp only [I.read_asType] at *
    exact both p q
  case case13 t i _ _ _ _ _ _ _ _ _ _ =>
    cases t <;> cases i
    all_goals first | (simp only [T.read, I.read, Input.test, accepts]; exact checks_false) | (exfalso; solve_by_elim)

def merge (a b : Check T) : Check T := do
  let x ← a
  let y ← b
  return .join x y

abbrev Computes := Sim T.read

theorem merge_ok {a b f g} (ha : Computes a f) (hb : Computes b g) :
    Computes (merge a b) (fun σ => do return .join (← f σ) (← g σ)) := by
  refine ha.bind (read' := T.read) (step := fun x => b.bind fun y => .ok (.join x y)) (g := fun σ x => do return Ty.join x (← g σ)) ?_
  intro x
  exact hb.bind (read' := T.read) (step := fun y => .ok (.join x y)) (g := fun σ y => some (Ty.join (x.read σ) y)) (fun y => Sim.ret (T.join x y))

def pick (k : String) : T → Check T
  | .never => .ok .never
  | .hole n => .error (.need n (.field k))
  | .field l a => if l = k then .ok a else .error .clash
  | .join a b => merge (pick k a) (pick k b)
  | _ => .error .clash

theorem pick_ok (k t) : Computes (pick k t) (fun σ => project k (T.read σ t)) := by
  induction t with
  | never => exact Sim.ret T.never
  | hole n =>
    constructor
    · rfl
    · intro σ y h
      cases he : σ n <;>
        simp [pick, T.read, Input.ty, he, project, Reflects, Issue.required, Shape.matches] at h ⊢
      exact h.1.symm
  | field l a =>
    by_cases h : l = k
    · simp [pick, T.read, project, h]; exact Sim.ret a
    · simp [pick, T.read, project, h]; exact Sim.fail
  | join _ _ ia ib => exact merge_ok ia ib
  | _ => exact Sim.fail

def call (a : T) : T → Check T
  | .never => .ok .never
  | .hole n => .error (.need n .arr)
  | .arr i t => (compare a i).bind (fun _ => .ok t)
  | .join x y => merge (call a x) (call a y)
  | _ => .error .clash

theorem call_ok (a t) : Computes (call a t) (fun σ => invoke (T.read σ a) (T.read σ t)) := by
  induction t with
  | never => exact Sim.ret T.never
  | hole n =>
    constructor
    · rfl
    · intro σ y h
      cases he : σ n <;>
        simp [call, T.read, Input.ty, he, invoke, Reflects, Issue.required, Shape.matches] at h ⊢
  | arr i t =>
    have eq : (fun σ => invoke (T.read σ a) (T.read σ (.arr i t))) =
        (fun σ => (ensure (accepts (a.read σ) (i.read σ).test)).bind fun _ => some (t.read σ)) := by
      funext σ
      simp [invoke, T.read, ensure]
      split <;> rfl
    rw [eq, call]
    exact (compare_correct a i).bind (g := fun σ _ => some (t.read σ)) (fun _ => Sim.ret t)
  | join _ _ ix iy => exact merge_ok ix iy
  | _ => exact Sim.fail

end Fresh.Refine
