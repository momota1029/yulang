import Goal.AtomicCoherence
import Goal.RecordMeet

set_option warningAsError true
set_option autoImplicit false

namespace Yulang.Goal.RecordCoherence

open GroundCheck CastExtension AtomicCoherence

inductive RecordView where
  | absent
  | universal
  | fields (row : RecordTy Empty .demand)

def merge : RecordView → RecordView → RecordView
  | .universal,_ | _,.universal => .universal
  | .absent,r => r
  | l,.absent => l
  | .fields l,.fields r => .fields (RecordMeet.combineFields r l)

def read : {p : Polarity} → Ty Empty p → RecordView
  | _,.never => .universal
  | .demand,.record fs => .fields fs
  | _,.inter a b => merge (read a) (read b)
  | _,_ => .absent
termination_by structural _ d => d

def RecordView.Observed (v : RecordView) (c : CastTable) (k : Nat) (q : Probe) : Prop :=
  match v with
  | .absent => False
  | .universal => True
  | .fields ds => q.holdsAt c k (.record ds)

def RecordProbe : Probe → Prop
  | .field .. | .records => True
  | _ => False

private theorem obs_merge (a b : RecordView) (c : CastTable) (k : Nat) (q : Probe) :
    (merge a b).Observed c k q ↔ a.Observed c k q ∨ b.Observed c k q := by
  cases a <;> cases b <;> try simp [merge,RecordView.Observed]
  rw [RecordMeet.obs,Order.demand_inter_probes]

/-- Field and record-root probes ignore nonrecord alternatives of the
demand. A bottom arm still supplies every observation. -/
theorem record_view (d : Demand) (c : CastTable) (k : Nat) (q : Probe)
    (isRecord : RecordProbe q) :
    q.holdsAt c k d ↔ (read d).Observed c k q := by
  cases d with
  | param impossible => exact nomatch impossible
  | inter a b =>
    rw [Order.demand_inter_probes,read,obs_merge,record_view a c k q isRecord,record_view b c k q isRecord]
  | record fs => exact Iff.rfl
  | _ =>
    cases q <;> try contradiction
    all_goals cases k <;> simp [read,RecordView.Observed,Probe.holdsAt,Probe.step]
termination_by sizeOf d
decreasing_by all_goals subst_vars; simp_wf; simp +arith

theorem accept_universal (d : Demand) (r : RecordTy Empty .producer)
    (view : read d = .universal) : Guarantee d (.record r) := by
  intro c k q passed
  cases q <;> try (first | exact triv c k d | (cases k <;> contradiction))
  case records =>
    have e := record_view d c k .records True.intro
    rw [view] at e
    exact e.mpr True.intro
  case field l payload =>
    have e := record_view d c k (.field l payload) True.intro
    rw [view] at e
    exact e.mpr True.intro

theorem reject_absent (d : Demand) (r : RecordTy Empty .producer)
    (view : read d = .absent) : ¬ Guarantee d (.record r) := by
  intro falseProof
  have accepted := falseProof CastTable.empty 0 .records True.intro
  have e := record_view d CastTable.empty 0 .records True.intro
  rw [view] at e
  exact e.mp accepted

def FieldGuarantees (positive : RecordTy Empty .producer) (negative : RecordTy Empty .demand) : Prop :=
  ∀ label u, fieldAt positive label = some u →
    ∃ v, fieldAt negative label = some v ∧ Guarantee v u

theorem record_iff (d : Demand) (positive : RecordTy Empty .producer)
    (negative : RecordTy Empty .demand) (view : read d = .fields negative) :
    Guarantee d (.record positive) ↔ FieldGuarantees positive negative := by
  constructor
  · intro global label u used
    have observed := global CastTable.empty 0 (.field label .trivial)
      ((holds_field _ _ _ _ _).mpr ⟨u,used,triv _ _ _⟩)
    have e := record_view d CastTable.empty 0 (.field label .trivial) True.intro
    rw [view] at e
    obtain ⟨v,found,_⟩ := (holds_field _ _ _ _ _).mp (e.mp observed)
    refine ⟨v,found,?_⟩
    intro c k q h
    have readField := global c k (.field label q) ((holds_field _ _ _ _ _).mpr ⟨u,used,h⟩)
    have other := record_view d c k (.field label q) True.intro
    rw [view] at other
    obtain ⟨actual,same,there⟩ := (holds_field _ _ _ _ _).mp (other.mp readField)
    rw [found] at same
    cases same
    exact there
  · intro fields c k q seen
    cases q <;> try (first | exact triv c k d | (cases k <;> contradiction))
    case records =>
      have e := record_view d c k .records True.intro
      rw [view] at e
      apply e.mpr
      cases k <;> exact True.intro
    case field label q =>
      obtain ⟨u,displayed,h⟩ := (holds_field _ _ _ _ _).mp seen
      obtain ⟨v,found,good⟩ := fields label u displayed
      have e := record_view d c k (.field label q) True.intro
      rw [view] at e
      exact e.mpr ((holds_field _ _ _ _ _).mpr ⟨v,found,good c k q h⟩)

def compareFields (recurse : Demand → MonoTy → Bool) (positive : RecordTy Empty .producer)
    (negative : RecordTy Empty .demand) : Bool :=
  (RecordDecision.labels positive).all fun l =>
    match fieldAt positive l with
    | none => true
    | some u =>
      match fieldAt negative l with
      | none => false
      | some v => recurse v u

theorem compare_fields_sound (rec : Demand → MonoTy → Bool)
    (positive : RecordTy Empty .producer) (negative : RecordTy Empty .demand)
    (sound : ∀ l u v, fieldAt positive l = some u → fieldAt negative l = some v →
      rec v u = true → Guarantee v u)
    (accepted : compareFields rec positive negative = true) : FieldGuarantees positive negative := by
  intro l u used
  have step := List.all_eq_true.mp accepted l (RecordDecision.labels_complete positive l u used)
  cases found : fieldAt negative l with
  | none => simp [used,found] at step
  | some v => exact ⟨v,rfl,sound l u v used found (by simpa [used,found] using step)⟩

theorem compare_fields_covers (rec : Demand → MonoTy → Bool)
    (positive : RecordTy Empty .producer) (negative : RecordTy Empty .demand)
    (covers : ∀ l u v, fieldAt positive l = some u → fieldAt negative l = some v →
      Guarantee v u → rec v u = true)
    (known : FieldGuarantees positive negative) : compareFields rec positive negative = true := by
  apply List.all_eq_true.mpr
  intro l _
  cases used : fieldAt positive l with
  | none => simp
  | some u =>
    obtain ⟨v,seen,valid⟩ := known l u used
    simpa [used,seen] using covers l u v used seen valid

def eval : Nat → Demand → MonoTy → Bool
  | 0,_,_ => false
  | fuel+1,d,.record ps =>
    match read d with
    | .universal => true
    | .absent => false
    | .fields ns => compareFields (eval fuel) ps ns
  | _+1,d,p => AtomicCoherence.check d p

mutual
  def supported : {p : Polarity} → Ty Empty p → Bool
    | .producer,.record row => supportedRow row
    | .producer,t => AtomicCoherence.supported t
    | .demand,_ => false
  termination_by structural _ t => t

  def supportedRow : {p : Polarity} → RecordTy Empty p → Bool
    | _,.nil => true
    | _,.cons _ t tail => supported t && supportedRow tail
  termination_by structural _ f => f
end

private theorem supported_payload (fs : RecordTy Empty .producer) : ∀ l t,
    fieldAt fs l = some t → supportedRow fs = true → supported t = true := by
  apply RecordTy.rec (motive_1 := fun _ _ => True)
    (motive_2 := fun p fs => match p with
      | .producer => ∀ l t, fieldAt fs l = some t → supportedRow fs = true → supported t = true
      | .demand => True) (t := fs)
  all_goals try (intros; exact True.intro)
  case nil =>
    intro p
    cases p with
    | demand => exact True.intro
    | producer => intro l t impossible; simp [fieldAt] at impossible
  case cons =>
    intro p label u rest _ ih
    cases p with
    | demand => exact True.intro
    | producer =>
      intro l t h inside
      have parts := Bool.and_eq_true_iff.mp inside
      by_cases now : label=l
      · have eq : u=t := by simpa [fieldAt,now] using h
        rw [← eq]
        exact parts.1
      · exact ih l t (by simpa [fieldAt,now] using h) parts.2

theorem eval_sound (fuel : Nat) (d : Demand) (p : MonoTy)
    (checked : eval fuel d p = true) : Guarantee d p := by
  induction fuel generalizing d p with
  | zero => contradiction
  | succ depth ih =>
    cases p with
    | record ps =>
      cases code : read d with
      | universal => exact accept_universal d ps code
      | absent => simp [eval,code] at checked
      | fields ns =>
        apply (record_iff d ps ns code).mpr
        exact compare_fields_sound (eval depth) ps ns (fun _ u v _ _ => ih v u)
          (by simpa [eval,code] using checked)
    | _ => exact AtomicCoherence.check_sound _ _ checked

theorem eval_covers (fuel : Nat) (d : Demand) (p : MonoTy)
    (small : nodeCount p<fuel) (works : supported p = true) (known : Guarantee d p) :
    eval fuel d p = true := by
  induction fuel generalizing d p with
  | zero => omega
  | succ depth ih =>
    cases p with
    | record ps =>
      cases code : read d with
      | universal => simp [eval,code]
      | absent => exact False.elim (reject_absent d ps code known)
      | fields ns =>
        simp only [eval,code]
        apply compare_fields_covers (eval depth) ps ns _ ((record_iff d ps ns code).mp known)
        intro l u v source _ accepted
        have subSize := fieldNodeCount ps l u source
        simp only [nodeCount] at small
        exact ih v u (by omega) (supported_payload ps l u source works) accepted
    | _ =>
      apply (AtomicCoherence.check_exact d _ ?_).mpr known
      simpa only [supported] using works

def check (d : Demand) (p : MonoTy) : Bool := eval (nodeCount p+1) d p

theorem check_sound (d : Demand) (p : MonoTy) (passed : check d p = true) : Guarantee d p :=
  eval_sound _ _ _ passed

/-- Exact all-cast coherence for recursively nested positive records,
atomic unions, bottom and top. Negative fields may be arbitrary. -/
theorem check_exact (d : Demand) (p : MonoTy) (works : supported p = true) :
    check d p = true ↔ Guarantee d p :=
  ⟨check_sound _ _,eval_covers (nodeCount p+1) d p (Nat.lt_succ_self _) works⟩

def supportedPrepared (p : MonoTy) : Bool :=
  supported (ArrowUnion.prepare p)

def checkPrepared (d : Demand) (p : MonoTy) : Bool :=
  check d (ArrowUnion.prepare p)

private theorem guarantee_prepare (d : Demand) (p : MonoTy) :
    Guarantee d (ArrowUnion.prepare p) ↔ Guarantee d p := by
  constructor
  · intro known c k q h
    exact known c k q ((ArrowUnion.observations p c k q).mpr h)
  · intro known c k q h
    exact known c k q ((ArrowUnion.observations p c k q).mp h)

theorem prepared_sound (d : Demand) (p : MonoTy) (pass : checkPrepared d p = true) :
    Guarantee d p :=
  (guarantee_prepare _ _).mp (check_sound _ _ pass)

theorem prepared_exact (d : Demand) (p : MonoTy) (within : supportedPrepared p = true) :
    checkPrepared d p = true ↔ Guarantee d p :=
  (check_exact d (ArrowUnion.prepare p) within).trans (guarantee_prepare _ _)

def verify (s : Scheme) (a : Lexical.Assignment s.parameters) : Bool :=
  (List.finRange s.parameters).all (fun i => checkPrepared (a .demand i) (a .producer i)) &&
    LexicalWitness.verifies s a

theorem verify_sound (s : Scheme) (a : Lexical.Assignment s.parameters) (pass : verify s a = true) :
    TypeRelabel.Model s a := by
  obtain ⟨pairs,edges⟩ := Bool.and_eq_true_iff.mp pass
  exact ⟨fun i => prepared_sound _ _ (List.all_eq_true.mp pairs i (by simp)),
    fun b used => LexicalWitness.checks_sound a b (List.all_eq_true.mp edges b used)⟩

theorem verify_exact (s : Scheme) (a : Lexical.Assignment s.parameters)
    (pairs : ∀ i, supportedPrepared (a .producer i) = true) (edges : ClosedBounds.SupportedAt s a) :
    verify s a = true ↔ TypeRelabel.Model s a := by
  refine ⟨verify_sound s a,?_⟩
  rintro ⟨coherent,held⟩
  exact Bool.and_eq_true_iff.mpr
    ⟨List.all_eq_true.mpr (fun i _ => (prepared_exact _ _ (pairs i)).mpr (coherent i)),
      (ClosedBounds.verifies_iff s a edges).mpr held⟩

#print axioms record_view
#print axioms record_iff
#print axioms check_exact
#print axioms prepared_exact
#print axioms verify_exact
end Yulang.Goal.RecordCoherence
