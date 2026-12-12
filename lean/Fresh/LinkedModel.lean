import Fresh.LinkedOrder

/-!
The only payload source in this fragment is the common argument.
Generalizing a member thus gives one of two families, up to widening.
Whether a finite nominal result can be derived is a per-member fact.
-/
namespace Fresh.BodySource.Program
open Deferred Fresh.Union RecBlock

inductive Form where
  | relay
  | openResult
  deriving Repr, DecidableEq

def Form.specialize : Form → Input → Signature
  | .relay, x => ⟨x,x⟩
  | .openResult, x => ⟨.any,x⟩

def form (r : Report) (i : Nat) :=
  if (headsAt r.bounds i).isEmpty then Form.openResult else Form.relay

/-- All parameters have type a. A member with a finite head returns a,
    the others may return any common b below a. -/
def model (r : Report) (a b : Input) : Assumptions :=
  fun i => ⟨a,if form r i = .relay then a else b⟩

variable {p : Program} {r : Report} {i j : Nat} {a b : Input}

def full (p : Program) : Report :=
  ⟨p.block.finalGraph,inferBounds p.registry p.block.rules⟩

theorem full_form (p : Program) (i) : form p.full i = .relay ↔ p.HasHead i := by
  have eq (o) : o ∈ headsAt p.full.bounds i ↔ Head p.registry p.group i o :=
    (head_mem _ _ _).trans ((bounds_exact _ _ _ _).trans (head_exact _ _ _ _))
  simp only [HasHead,← eq,form]
  cases headsAt p.full.bounds i <;> simp

theorem resolved_full (h : p.resolve = some r) : r = p.full := by
  obtain ⟨_,graph,bounds⟩ := (analyze_exact _ _ _).mp ((p.resolve_exact _).mp h).1
  cases r
  congr 1

theorem form_exact (h : p.resolve = some r) (i) :
    form r i = .relay ↔ p.HasHead i := by
  rw [resolved_full h,full_form]

private theorem transfer (p : Program) (le : Below b.ty a.ty)
    (f : p.HasHead j → p.HasHead i) :
    Below (model p.full a b j).out.ty (model p.full a b i).out.ty := by
  simp only [model]
  split
  · rename_i hj
    rw [ite_eq_left ((full_form p _).mpr (f ((full_form p _).mp hj)))]
    exact .refl _
  · split
    · exact le
    · exact .refl _

theorem model_at {g root e} (stage : p.block.Stage g root) (le : Below b.ty a.ty)
    (mem : (i,e) ∈ p.group) (path : Components.Path g root i) :
    p.BodyOK (fun j z => z = model p.full a b j) (model p.full a b i).arg e
      (model p.full a b i).out.ty := by
  have settled := settled_body stage.base stage.ready path
    (b := e) (fun _ m => List.mem_flatMap.mpr ⟨(i,e),mem,m⟩)
  have sites : ∀ src, Contains e src → Site p.group i src := fun _ l => ⟨e,mem,l⟩
  clear mem
  induction e with
  | value e =>
    have site := sites (.seed e) rfl
    obtain ⟨o,wrap⟩ := settled
    have head := (full_form p i).mpr ⟨o,.value site wrap⟩
    exact ⟨⟨o,wrap _⟩,by simp only [model,head,↓reduceIte]; exact .refl _⟩
  | call j =>
    refine ⟨_,rfl,.refl _,transfer p le ?_⟩
    rintro ⟨o,hj⟩
    exact ⟨o,.call (sites (.copy j) rfl) hj⟩
  | select j k =>
    have site := sites (.dot j k) rfl
    obtain ⟨o,m,_,choice⟩ := settled
    have pick := (pick_exact p.registry p.group j k o m).mp choice
    have head := (full_form p j).mpr ⟨o,pick.1⟩
    refine ⟨o,m,a.ty,pick,⟨_,rfl,.refl _,?_⟩,_,rfl,.refl _,transfer p le ?_⟩
    · simp only [model,head,↓reduceIte]
      exact .refl _
    · rintro ⟨x,hx⟩
      exact ⟨x,.dot site pick.1 pick.2.1.1 hx⟩
  | branch l u left right =>
    exact ⟨left settled.1 (fun s m => sites s (.inl m)),right settled.2 (fun s m => sites s (.inr m))⟩

theorem model_global (h : p.resolve = some r) (le : Below b.ty a.ty) :
    p.Global (model r a b) := by
  rw [resolved_full h]
  exact fun i _ mem => model_at (resolved_stage h i) le mem .refl

/-- Concrete signatures for the other members, including all imports,
    obtained from one instantiation of the requested member. -/
def specialize (r : Report) (i : Nat) (x : Input) :=
  model r ((form r i).specialize x).arg x

theorem specialize_global (h : p.resolve = some r) (i x) : p.Global (specialize r i x) := by
  apply model_global h
  cases form r i
  · exact .refl _
  · exact Small.sub_any _

theorem specialize_self (r : Report) (i x) : specialize r i x i = (form r i).specialize x := by
  unfold specialize model
  cases form r i <;> rfl

theorem specialize_instance (h : p.resolve = some r) (dec : p.block.Declared i) (x) :
    p.Instance i ((form r i).specialize x) := by
  rw [← specialize_self]
  exact (specialize_global h i x).instance_of ((p.resolve_exact _).mp h).2 dec

/-- Every source signature is a widening of an instance of the form
    inferred for that member. No equality of all internal witnesses is needed. -/
theorem covers_form (h : form r i = .relay ↔ p.HasHead i) {s} (ok : p.Instance i s) :
    ∃ x, Below ((form r i).specialize x).ty s.ty := by
  cases eq : form r i with
  | relay =>
    exact ⟨s.arg,(arrow_order _ _ _ _).mpr ⟨.refl _,ok.payload (h.mp eq)⟩⟩
  | openResult =>
    exact ⟨s.out,(arrow_order _ _ _ _).mpr ⟨Small.sub_any _,.refl _⟩⟩

theorem covers (h : p.resolve = some r) {s} (ok : p.Instance i s) :
    ∃ x, Below ((form r i).specialize x).ty s.ty :=
  covers_form (form_exact h i) ok

theorem offers_exact (h : p.resolve = some r) (i t) :
    p.Offers i t ↔ p.block.Declared i ∧ ∃ x, Below ((form r i).specialize x).ty t := by
  constructor
  · rintro ⟨s,ok,sub⟩
    obtain ⟨x,le⟩ := covers h ok
    obtain ⟨n,atS⟩ := ok
    exact ⟨atS.declared,x,fun d hd => le d (sub d hd)⟩
  · rintro ⟨dec,x,le⟩
    exact ⟨_,specialize_instance h dec x,le⟩

theorem closed_exact (p : Program) : p.Closed ↔ p.Direct [] := by
  constructor
  · intro c
    obtain ⟨r,h⟩ := c.resolved
    exact ⟨c.1,fun _ dec => ⟨_,specialize_instance h dec .any⟩,by simp⟩
  · exact Direct.closed

end Fresh.BodySource.Program
