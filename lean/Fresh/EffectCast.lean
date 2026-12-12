import Fresh.EffectTransport

/-! A missing input annotation on an ordinary function is an open
    interface. Its expansion is chosen by the demand. Action consumers
    retain the standard contravariant input, covariant output order. -/
namespace Fresh.Effect

def Below (a b : Row n) := ∀ x, a x → b x

structure Arrow (n : Nat) where
  incoming : Row n
  outgoing : Row n

def Arrow.Sub (src dst : Arrow n) :=
  Below dst.incoming src.incoming ∧ Below src.outgoing dst.outgoing

inductive Header (n : Nat) where
  | omitted (body : Row n)
  | action (ty : Arrow n)

inductive Adapt : Header n → Arrow n → Prop where
  | ordinary (body incoming : Row n) :
    Adapt (.omitted body) ⟨incoming,join body incoming⟩
  | unchanged (ty : Arrow n) : Adapt (.action ty) ty

def Accepts (src : Header n) (dst : Arrow n) := ∃ ty, Adapt src ty ∧ ty.Sub dst

def Strict (P Q : Type) (a : P → Prop) (b : Q → Prop) (body : Row n)
    (f : P → Trace n Q) := ∀ x, a x → (f x).Fits body b

def Handles {P Q : Type} (a : P → Prop) (b : Q → Prop) (ty : Arrow n)
    (h : Trace n P → Trace n Q) :=
  ∀ x, x.Fits ty.incoming a → (h x).Fits ty.outgoing b

variable {n : Nat} {P Q : Type} {a : P → Prop} {b : Q → Prop} {f : P → Trace n Q}

theorem omitted_exact (body : Row n) (dst : Arrow n) :
    Accepts (.omitted body) dst ↔ Below body dst.outgoing ∧ Below dst.incoming dst.outgoing := by
  constructor
  · rintro ⟨ty,adapt,sub⟩
    cases adapt
    exact ⟨fun x m => sub.2 x (.inl m),fun x m => sub.2 x (.inr (sub.1 x m))⟩
  · rintro ⟨l,r⟩
    exact ⟨_,.ordinary _ dst.incoming,fun _ => id,fun x m => m.elim (l x) (r x)⟩

theorem action_exact (src dst : Arrow n) : Accepts (.action src) dst ↔ src.Sub dst := by
  constructor
  · rintro ⟨_,h,sub⟩; cases h; exact sub
  · exact fun h => ⟨_,.unchanged _,h⟩

theorem post_force_not_omitted (body incoming : Row n) {x} (m : incoming x) :
    Accepts (.omitted body) ⟨incoming,join body incoming⟩ ∧
      ¬ Accepts (.action ⟨fun _ => False,body⟩) ⟨incoming,join body incoming⟩ := by
  rw [omitted_exact,action_exact]
  exact ⟨⟨fun _ => Or.inl,fun _ => Or.inr⟩,fun sub => sub.1 x m⟩

theorem Handles.weaken {h : Trace n P → Trace n Q} {s t : Arrow n}
    (ok : Handles a b s h) (le : s.Sub t) : Handles a b t h :=
  fun x m => (ok x (m.mono le.1 (fun _ => id))).mono le.2 (fun _ => id)

theorem force_valid {body : Row n} (ok : Strict P Q a b body f) (incoming) :
    Handles a b ⟨incoming,join body incoming⟩ (force f) :=
  fun _ m => m.bind ok

theorem cast_sound {body : Row n} {dst : Arrow n} (ok : Strict P Q a b body f)
    (allowed : Accepts (.omitted body) dst) : Handles a b dst (force f) := by
  obtain ⟨_,h,sub⟩ := allowed
  cases h
  exact (force_valid ok _).weaken sub

/-- Both inclusions are necessary. Even with only natural payloads
    and results an adapter cannot promise to swallow any incoming key. -/
theorem universal_cast (body : Row n) (dst : Arrow n) :
    Accepts (.omitted body) dst ↔
      ∀ f : Nat → Trace n Nat, Strict _ _ (fun _ => True) (fun _ => True) body f →
        Handles (fun _ => True) (fun _ => True) dst (force f) := by
  refine ⟨fun ok _ valid => cast_sound valid ok,?_⟩
  intro h
  apply (omitted_exact _ _).mpr
  constructor
  · intro o mem
    have ok := h (fun _ => .ask o 1 .ret) (fun _ _ => ⟨mem,fun _ => trivial⟩) (.ret 0) trivial
    exact ok.1
  · intro o mem
    have ok := h .ret (fun _ _ => trivial) (.ask o 1 .ret) ⟨mem,fun _ => trivial⟩
    exact ok.1

theorem strict_semantics (fn : Trace n (P → Trace n Q)) (arg : Trace n P) :
    (fn.bind fun f => Trace.ret (force f)).bind (fun g => g arg) =
      fn.bind (fun f => arg.bind f) := by
  rw [Trace.assoc]
  rfl

theorem force_identity (arg : Trace n P) : force Trace.ret arg = arg := arg.bind_ret

end Fresh.Effect
