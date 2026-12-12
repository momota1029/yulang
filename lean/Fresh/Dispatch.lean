import Fresh.Flow

namespace Fresh.Flow
open Companion Qualified

/-- The existing structural solver can represent a chain of records over x. -/
def payload : Result → Option Shape
  | .leaf _ => some .param
  | .field k v => (payload v).map (.record k)
  | .nominal .. => none

def asReceiver : Shape → Receiver
  | .param => .var
  | .record k v => .record k (asReceiver v)

/-- Insert the payload expression for variable 0. Methods have no nested lambdas. -/
private def insertArg (p : Shape) : Raw → Raw
  | .var 0 => p.raw
  | .var (i+1) => .var (i+1)
  | .lit b => .lit b
  | .lam b => .lam b
  | .app f a => .app (insertArg p f) (insertArg p a)
  | .branch c a b => .branch (insertArg p c) (insertArg p a) (insertArg p b)
  | .record k v => .record k (insertArg p v)
  | .get v k => .get (insertArg p v) k

private theorem shape_slots (p : Shape) : p.raw.slots = 0 := by
  induction p <;> simp_all [Shape.raw, Raw.slots]

private theorem slots_eq (p : Shape) (e : Raw) : (insertArg p e).slots = e.slots := by
  induction e with
  | var i => cases i <;> simp [insertArg, Raw.slots, shape_slots]
  | _ => simp_all [insertArg, Raw.slots]

def specialize (p : Shape) (m : Method) : Method :=
  ⟨insertArg p m.body, by rw [slots_eq, m.closedSlots]⟩

def withPayload (p : Shape) (c : Site) : Site := { c with arg := p.fill c.arg }

/-- Outer nominal lookup happens before any call-site substitution. -/
def dispatch (w : World) (e : Term 0) (k : String) (cs : List Site) : Option (List Answer) := do
  match result e with
  | .nominal o v =>
    let p ← payload v
    match w.member o k with
    | some m => direct (specialize p m) cs
    | none => run w (.construct o) k (cs.map (withPayload p))
  | t =>
    let p ← payload t
    run w (.structural (asReceiver p)) k cs

private theorem infer_shape (p : Shape) (x : Input) (σ n) :
    infer [x.ty] (decorate σ n p.raw) = some (p.fill x).ty := by
  induction p <;> simp_all [Shape.raw, Shape.fill, decorate, infer, Input.ty]

private theorem infer_insert (p : Shape) (x : Input) (e : Raw) (h : e.slots = 0)
    (σ τ : Assignment) (n : Nat) :
    infer [x.ty] (decorate σ n (insertArg p e)) =
      infer [(p.fill x).ty] (decorate τ n e) := by
  induction e generalizing n with
  | var i =>
    cases i with
    | zero => exact infer_shape p x σ n
    | succ j => simp [insertArg, decorate, infer]
  | lam => simp [Raw.slots] at h
  | _ =>
    simp only [Raw.slots, Nat.add_eq_zero_iff] at h
    simp_all [insertArg, decorate, infer, slots_eq]

theorem specialize_exact (p : Shape) (m : Method) (x : Input) (t : Ty) :
    Typing [x.ty] (bodyAt (specialize p m) x) t ↔
      Typing [(p.fill x).ty] (bodyAt m (p.fill x)) t := by
  rw [principal, principal]
  simp only [bodyAt, specialize, infer_insert p x m.body m.closedSlots
    (assign [x]) (assign [p.fill x])]

private theorem has_input (m : Method) :
    (∃ t, Derives (fun _ => True) [] (.lam m.body) t) ↔
      ∃ x : Input, ∃ t, Typing [x.ty] (bodyAt m x) t := by
  have inst (x : Input) :
      (synth [] (.lam m.body)).instantiate [x] =
        (infer [x.ty] (bodyAt m x)).map (Ty.arr x) := by
    rw [instantiate_eq _ _ _ (by simp [Raw.slots, m.closedSlots])]
    simp [decorate, infer, bodyAt, assign]
    cases infer [x.ty] (decorate (assign [x]) 1 m.body) <;> rfl
  constructor
  · rintro ⟨t, ht⟩
    obtain ⟨xs, u, hu, _⟩ := synth_complete ht
    have len : xs.length = 1 := by
      unfold Scheme.instantiate at hu
      split at hu
      · rename_i h; simpa [synth, Raw.slots, m.closedSlots] using h
      · contradiction
    obtain ⟨x, rfl⟩ := List.length_eq_one_iff.mp len
    rw [inst] at hu
    obtain ⟨v, hv, _⟩ := Option.map_eq_some_iff.mp hu
    exact ⟨x, v, sound hv⟩
  · rintro ⟨x, t, ht⟩
    obtain ⟨v, hv, _⟩ := complete ht
    exact ⟨_, synth_sound (xs := [x]) (by rw [inst, hv]; rfl)⟩

private theorem checks_exact (p : Shape) (m : Method) (cs ts) :
    Checks (specialize p m) cs ts ↔ Checks m (cs.map (withPayload p)) ts := by
  constructor
  · intro h
    induction h with
    | nil => constructor
    | cons ht _ ih => exact .cons ((specialize_exact _ _ _ _).mp ht) ih
  · induction cs generalizing ts with
    | nil => intro h; cases h; constructor
    | cons c cs ih =>
      intro h
      cases h with
      | cons ht rest => exact .cons ((specialize_exact _ _ _ _).mpr ht) (ih _ rest)

def unpack : Tree Input → Option Input
  | .leaf x => some x
  | .field k v => (unpack v).map (.field k)
  | .nominal .. => none

theorem payload_exact {v p} (h : payload v = some p) (x : Input) :
    unpack (plug (.leaf x) v) = some (p.fill x) := by
  induction v generalizing p with
  | leaf => simp [payload] at h; subst p; rfl
  | nominal => contradiction
  | field k v ih =>
    obtain ⟨q, hq, rfl⟩ := Option.map_eq_some_iff.mp h
    simp [plug, unpack, ih hq, Shape.fill]

def Returns (e : Term 0) (o : Owner) (v : Result) :=
  ∀ x : Input, evaluate Fin.elim0 (.leaf x) e = .nominal o (plug (.leaf x) v)

theorem dispatch_principal {w : World} {e o k v p m}
    (ret : Returns e o v) (shape : payload v = some p) (found : w.member o k = some m)
    (cs ts) :
    ((∃ x : Input, ∃ t, Typing [(p.fill x).ty] (bodyAt m (p.fill x)) t) ∧
      Checks m (cs.map (withPayload p)) ts) ↔
      ∃ as, dispatch w e k cs = some as ∧ Fits as ts := by
  have eq : dispatch w e k cs = direct (specialize p m) cs := by
    simp [dispatch, (nominal_iff _ _ _).mpr ret, shape, found]
  rw [eq, ← direct_principal, has_input, checks_exact]
  simp only [specialize_exact]

theorem dispatch_fallback {w : World} {e o k v p}
    (ret : Returns e o v) (shape : payload v = some p) (miss : w.member o k = none)
    (cs as) :
    dispatch w e k cs = some as ↔
      ∃ i, Only (w.scope.roles k) i ∧ Uses w.scope .var k (some i)
        ((cs.map (withPayload p)).map (Site.atOwner (some o))) as := by
  rw [← fallback_exact miss]
  simp [dispatch, (nominal_iff _ _ _).mpr ret, shape, miss]

theorem dispatch_unknown (w : World) (e : Term 0)
    (id : ∀ x : Input, evaluate Fin.elim0 (.leaf x) e = .leaf x) (k cs as) :
    dispatch w e k cs = some as ↔ ∃ i, Picks w.scope .var k i ∧
      Uses w.scope .var k i (cs.map (Site.atOwner none)) as := by
  have h := id .any
  rw [← result_exact] at h
  have eq : result e = .leaf () := by
    cases he : result e <;> simp_all [plug]
  simp [dispatch, eq, payload, asReceiver, run, Qualified.let_exact]

end Fresh.Flow
