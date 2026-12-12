import Fresh.LinkedScheme

/-!
Answer finite Input requests by specializing the saved family. The
semantic result for arbitrary Ty goals is Program.principal.
-/
namespace Fresh.BodySource.Program
open RecBlock

/-- Candidate parameter for the structural solver, even for requests
    it will reject. No compatibility check is done here. -/
def Form.parameter : Form → Input → Input
  | .relay, .arr a _ => a
  | .openResult, .arr _ b => b
  | _, _ => .any

def Form.choose (f : Form) (t : Input) : Option Input :=
  let x := f.parameter t
  if accepts (f.specialize x).ty t.test then some x else none

def Exports.instantiate (e : Exports) (q : Request) : Option Signature := do
  let f ← e.entries.lookup q.1
  let x ← f.choose q.2
  return f.specialize x

def Exports.answer (e : Exports) (qs : List Request) := qs.mapM e.instantiate

def answer (p : Program) (qs : List Request) := p.infer.bind fun e => e.answer qs

def Realizes (p : Program) : List Request → List Signature → Prop
  | [], [] => True
  | q :: qs, s :: ss => p.Instance q.1 s ∧ Below s.ty q.2.ty ∧ p.Realizes qs ss
  | _, _ => False

theorem Form.parameter_complete {f : Form} {t x} (le : Below (f.specialize x).ty t.ty) :
    Below (f.specialize (f.parameter t)).ty t.ty := by
  cases t with
  | any => exact (input_exact _ _).mp (any_ok _)
  | atom | field => simp [← input_exact,Signature.ty,Input.test,accepts] at le
  | arr a b =>
    obtain ⟨arg,out⟩ := (arrow_order _ _ _ _).mp le
    cases f with
    | openResult => exact (arrow_order _ _ _ _).mpr ⟨Small.sub_any _,.refl _⟩
    | relay => exact (arrow_order _ _ _ _).mpr ⟨.refl _,fun d hd => arg d (out d hd)⟩

theorem Form.choose_sound {f : Form} {t x} (ok : f.choose t = some x) :
    Below (f.specialize x).ty t.ty := by
  simp only [choose] at ok
  split at ok
  · cases ok
    exact (input_exact _ _).mp (by assumption)
  · contradiction

theorem Form.choose_complete {f : Form} {t x} (le : Below (f.specialize x).ty t.ty) :
    ∃ y, f.choose t = some y :=
  ⟨_,ite_eq_left ((input_exact _ _).mpr (Form.parameter_complete le))⟩

variable {p : Program} {e : Exports} {q : Request} {qs : List Request}
  {s : Signature} {ss : List Signature}

theorem Exports.instantiated (ok : e.instantiate q = some s) :
    e.Binds q.1 s ∧ Below s.ty q.2.ty := by
  simp only [Exports.instantiate,Option.bind_eq_bind,Option.bind_eq_some_iff,
    pure,Option.some.injEq] at ok
  obtain ⟨f,lookup,x,choice,rfl⟩ := ok
  exact ⟨⟨f,x,lookup,rfl⟩,Form.choose_sound choice⟩

theorem Exports.instantiate_iff (e : Exports) (q : Request) :
    (∃ s, e.instantiate q = some s) ↔ ∃ s, e.Binds q.1 s ∧ Below s.ty q.2.ty := by
  constructor
  · rintro ⟨s,ok⟩
    exact ⟨s,instantiated ok⟩
  · rintro ⟨_,⟨f,x,lookup,rfl⟩,fit⟩
    obtain ⟨y,choice⟩ := Form.choose_complete fit
    exact ⟨f.specialize y,by simp [instantiate,lookup,choice]⟩

theorem instantiate_sound (h : p.infer = some e) (ok : e.instantiate q = some s) :
    p.Instance q.1 s ∧ Below s.ty q.2.ty :=
  (Exports.instantiated ok).imp_left (binding_sound h)

theorem instantiate_exact (h : p.infer = some e) (q : Request) :
    (∃ s, e.instantiate q = some s) ↔ p.Offers q.1 q.2.ty := by
  constructor
  · rintro ⟨s,ok⟩
    exact ⟨s,instantiate_sound h ok⟩
  · rintro ⟨s,ok,le⟩
    obtain ⟨z,bind,sub⟩ := binding_complete h ok
    exact (e.instantiate_iff _).mpr ⟨z,bind,fun d hd => sub d (le d hd)⟩

theorem Exports.realizes (sound : ∀ i s, e.Binds i s → p.Instance i s)
    (run : e.answer qs = some ss) : p.Realizes qs ss := by
  unfold Exports.answer at run
  induction qs generalizing ss with
  | nil => simp at run; subst ss; trivial
  | cons q qs ih =>
    simp only [List.mapM_cons,Option.bind_eq_bind,Option.bind_eq_some_iff,
      pure,Option.some.injEq] at run
    obtain ⟨s,use,ts,rest,rfl⟩ := run
    obtain ⟨bind,fit⟩ := instantiated use
    exact ⟨sound _ _ bind,fit,ih rest⟩

theorem Exports.answer_exact (e : Exports) (qs : List Request) :
    (∃ ss, e.answer qs = some ss) ↔ e.Admits (qs.map goal) := by
  unfold Exports.answer Admits
  induction qs with
  | nil => simp
  | cons q qs ih =>
    rw [List.map_cons,List.forall_mem_cons,← ih]
    constructor
    · rintro ⟨ss,run⟩
      simp only [List.mapM_cons,Option.bind_eq_bind,Option.bind_eq_some_iff] at run
      obtain ⟨s,first,ts,rest,_⟩ := run
      exact ⟨(e.instantiate_iff q).mp ⟨s,first⟩,ts,rest⟩
    · rintro ⟨ok,ts,rest⟩
      obtain ⟨s,first⟩ := (e.instantiate_iff q).mpr ok
      exact ⟨s::ts,by simp [List.mapM_cons,first,rest]⟩

theorem answer_sound (h : p.answer qs = some ss) :
    p.Direct [] ∧ p.Realizes qs ss := by
  obtain ⟨e,ok,run⟩ := Option.bind_eq_some_iff.mp h
  exact ⟨(admits_exact ok []).mp (by simp [Exports.Admits]),
    Exports.realizes (fun _ _ => binding_sound ok) run⟩

theorem answer_exact (p : Program) (qs : List Request) :
    (∃ ss, p.answer qs = some ss) ↔ p.Direct (qs.map goal) := by
  rw [← p.principal]
  simp only [answer,Option.bind_eq_some_iff,← Exports.answer_exact,← exists_and_left]
  exact exists_comm

theorem answer_none (p : Program) (qs : List Request) :
    p.answer qs = none ↔ ¬ p.Direct (qs.map goal) := by
  rw [← answer_exact,← Option.isSome_iff_exists,Option.not_isSome_iff_eq_none]

end Fresh.BodySource.Program
