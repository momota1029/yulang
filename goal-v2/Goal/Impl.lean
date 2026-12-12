import Goal.Spec

set_option warningAsError true
set_option autoImplicit false

namespace Yulang.Goal.Impl

/-- Both compiled views of one annotation agree at every cast table,
depth and probe, not just at the empty table or at visible heads. -/
def Mirrored (positive : MonoTy) (negative : Demand) : Prop :=
  positive.Valid ∧ negative.Valid ∧ ∀ c n q,
    Probe.holdsAt c n positive q ↔ Probe.holdsAt c n negative q

private def positive {n : Nat} (x : Assignment n) (a : AnnotationTy (Fin n)) : MonoTy :=
  (a.toTy .producer).subst x

private def negative {n : Nat} (x : Assignment n) (a : AnnotationTy (Fin n)) : Demand :=
  (a.toTy .demand).subst x

private def fieldView {n : Nat} (x : Assignment n) (p : Polarity)
    (fields : List (Nat × AnnotationTy (Fin n))) : RecordTy Empty p :=
  match ((AnnotationTy.record fields).toTy p).subst x with
  | .record fs => fs
  | _ => .nil

private def argView {n : Nat} (x : Assignment n) (p : Polarity)
    (args : List (Variance × AnnotationTy (Fin n))) : TyArgs Empty p :=
  match ((AnnotationTy.applied 0 args).toTy p).subst x with
  | .tycon _ a => a
  | _ => .nil

private def FieldsMirrored (a : RecordTy Empty .producer) (b : RecordTy Empty .demand) : Prop :=
  a.Valid ∧ b.Valid ∧ ∀ table depth label probe,
    Probe.holdsAt table depth (.record a) (.field label probe) ↔
    Probe.holdsAt table depth (.record b) (.field label probe)

private def slotHolds {p : Polarity} (table : CastTable) (depth : Nat)
    (a : TyArgs Empty p) (index : Nat) (test : SlotTest Probe) : Prop :=
  Probe.holdsAt table depth (.tycon 0 a) (.slot 0 index test)

private def ArgsMirrored (a : TyArgs Empty .producer) (b : TyArgs Empty .demand) : Prop :=
  a.Valid ∧ b.Valid ∧ a.modes = b.modes ∧ ∀ table depth index probe,
    slotHolds table depth a index probe ↔ slotHolds table depth b index probe

private theorem arrowMirrored {a c : MonoTy} {b d : Demand}
    (arg : Mirrored a b) (out : Mirrored c d) :
    Mirrored (.arrow b c) (.arrow a d) := by
  refine ⟨⟨arg.2.1,out.1⟩,⟨arg.1,out.2.1⟩,?_⟩
  intro table depth test
  cases test <;> try (cases depth <;> rfl)
  case call v q =>
    cases depth with
    | zero =>
      have h := out.2.2 table 0 q
      change (True ∧ _) ↔ (True ∧ _) 
      exact and_congr_right (fun _ => h)
    | succ depth =>
      change ((∀ q, Probe.holdsAt CastTable.empty depth b q →
                       Probe.holdsAt table depth v q) ∧ Probe.holdsAt table (depth+1) c q) ↔
             ((∀ q, Probe.holdsAt CastTable.empty depth a q →
                       Probe.holdsAt table depth v q) ∧ Probe.holdsAt table (depth+1) d q)
      refine and_congr ?_ (out.2.2 table _ q)
      exact ⟨fun h q seen => h q ((arg.2.2 _ _ q).mp seen),
             fun h q seen => h q ((arg.2.2 _ _ q).mpr seen)⟩

private theorem fieldAtCons {p : Polarity} (table : CastTable) (depth : Nat)
    (label key : Nat) (a : Ty Empty p) (rest : RecordTy Empty p) (test : Probe) :
    Probe.holdsAt table depth (.record (.cons label a rest)) (.field key test) =
      (if label = key then Probe.holdsAt table depth a test
       else Probe.holdsAt table depth (.record rest) (.field key test)) := by
  cases depth <;> rfl

private theorem fieldsCons {a : MonoTy} {b : Demand}
    {as : RecordTy Empty .producer} {bs : RecordTy Empty .demand}
    (label : Nat) (head : Mirrored a b) (tail : FieldsMirrored as bs) :
    FieldsMirrored (.cons label a as) (.cons label b bs) := by
  refine ⟨⟨head.1,tail.1⟩,⟨head.2.1,tail.2.1⟩,?_⟩
  intro table depth key test
  rw [fieldAtCons,fieldAtCons]
  by_cases yes : label = key
  · simpa only [ite_eq_left yes] using head.2.2 table depth test
  · simpa only [ite_eq_right yes] using tail.2.2 table depth key test

private theorem recordMirrored {a : RecordTy Empty .producer} {b : RecordTy Empty .demand}
    (fields : FieldsMirrored a b) : Mirrored (.record a) (.record b) := by
  refine ⟨fields.1,fields.2.1,?_⟩
  intro table depth probe
  cases probe <;> try (cases depth <;> rfl)
  exact fields.2.2 table depth _ _

private theorem slotFamily {p : Polarity} (table : CastTable) (depth : Nat)
    (a : TyArgs Empty p) (family expected index : Nat) (test : SlotTest Probe) :
    Probe.holdsAt table depth (.tycon family a) (.slot expected index test) ↔
      family = expected ∧ slotHolds table depth a index test := by
  cases a <;> cases depth <;> simp [slotHolds,Probe.holdsAt,Probe.step]

/-- Entering a slot after the first discards the current slot, regardless
of its direction. A nil tail offers no observation. -/
private theorem succSlot {p : Polarity} (table : CastTable) (depth : Nat)
    (a : TyArgs Empty p) (index : Nat) (test : SlotTest Probe) :
    (∀ t : Ty Empty p, slotHolds table depth (.cov t a) (index+1) test ↔
      slotHolds table depth a index test) ∧
    (∀ t : Ty Empty p.flip, slotHolds table depth (.contra t a) (index+1) test ↔
      slotHolds table depth a index test) ∧
    (∀ lo : MonoTy, ∀ hi : Demand, slotHolds table depth (.inv lo hi a) (index+1) test ↔
      slotHolds table depth a index test) ∧
    (slotHolds table depth (.unused a) (index+1) test ↔ slotHolds table depth a index test) := by
  cases a <;> cases depth <;> simp [slotHolds,Probe.holdsAt,Probe.step]

private theorem covMirrored {a : MonoTy} {b : Demand}
    {as : TyArgs Empty .producer} {bs : TyArgs Empty .demand}
    (head : Mirrored a b) (tail : ArgsMirrored as bs) :
    ArgsMirrored (.cov a as) (.cov b bs) := by
  refine ⟨⟨head.1,tail.1⟩,⟨head.2.1,tail.2.1⟩,congrArg _ tail.2.2.1,?_⟩
  intro table depth index test
  cases index with
  | zero =>
    cases test <;> try (cases depth <;> rfl)
    rename_i q
    have h := head.2.2 table depth q
    cases depth <;> simpa [slotHolds,Probe.holdsAt,Probe.step] using h
  | succ k =>
    exact ((succSlot table depth as k test).1 a).trans
      ((tail.2.2.2 table depth k test).trans ((succSlot table depth bs k test).1 b).symm)

private theorem contraMirrored {a : MonoTy} {b : Demand}
    {as : TyArgs Empty .producer} {bs : TyArgs Empty .demand}
    (head : Mirrored a b) (tail : ArgsMirrored as bs) :
    ArgsMirrored (.contra b as) (.contra a bs) := by
  refine ⟨⟨head.2.1,tail.1⟩,⟨head.1,tail.2.1⟩,congrArg _ tail.2.2.1,?_⟩
  intro table depth index test
  cases index with
  | zero =>
    cases test <;> try (cases depth <;> rfl)
    rename_i v
    cases depth with
    | zero => rfl
    | succ d =>
      have h : (∀ q, Probe.holdsAt CastTable.empty d b q → Probe.holdsAt table d v q) ↔
               (∀ q, Probe.holdsAt CastTable.empty d a q → Probe.holdsAt table d v q) :=
        ⟨fun f q seen => f q ((head.2.2 _ _ q).mp seen),
         fun f q seen => f q ((head.2.2 _ _ q).mpr seen)⟩
      exact and_congr Iff.rfl h
  | succ k =>
    exact ((succSlot table depth as k test).2.1 b).trans
      ((tail.2.2.2 table depth k test).trans ((succSlot table depth bs k test).2.1 a).symm)

private theorem invMirrored {a : MonoTy} {b : Demand}
    {as : TyArgs Empty .producer} {bs : TyArgs Empty .demand}
    (head : Mirrored a b) (tail : ArgsMirrored as bs) :
    ArgsMirrored (.inv a b as) (.inv a b bs) := by
  have closed : ∀ table, Guarantees table a b := fun table depth test held =>
    (head.2.2 table depth test).mpr held
  refine ⟨⟨head.1,head.2.1,closed,tail.1⟩,⟨head.1,head.2.1,closed,tail.2.1⟩,
      congrArg _ tail.2.2.1,?_⟩
  intro table depth index test
  cases index with
  | zero =>
    cases test <;> try (cases depth <;> rfl)
    · rename_i c q
      have h := not_congr (head.2.2 c depth q).symm
      cases depth <;> simpa [slotHolds,Probe.holdsAt,Probe.step] using h
    · rename_i c q
      have h := head.2.2 c depth q
      cases depth <;> simpa [slotHolds,Probe.holdsAt,Probe.step] using h
  | succ k =>
    exact ((succSlot table depth as k test).2.2.1 a b).trans
      ((tail.2.2.2 table depth k test).trans ((succSlot table depth bs k test).2.2.1 a b).symm)

private theorem unusedMirrored {as : TyArgs Empty .producer} {bs : TyArgs Empty .demand}
    (tail : ArgsMirrored as bs) : ArgsMirrored (.unused as) (.unused bs) := by
  refine ⟨tail.1,tail.2.1,congrArg _ tail.2.2.1,?_⟩
  intro table depth index test
  cases index with
  | zero => cases test <;> cases depth <;> rfl
  | succ k =>
    exact (succSlot table depth as k test).2.2.2.trans
      ((tail.2.2.2 table depth k test).trans (succSlot table depth bs k test).2.2.2.symm)

private theorem appliedMirrored {a : TyArgs Empty .producer} {b : TyArgs Empty .demand}
    (family : Nat) (args : ArgsMirrored a b) : Mirrored (.tycon family a) (.tycon family b) := by
  obtain ⟨v,w,modes,slots⟩ := args
  refine ⟨v,w,?_⟩
  intro table depth test
  cases test with
  | slot expected idx probe =>
    rw [slotFamily,slotFamily,slots table depth idx probe]
  | _ =>
    cases a <;> cases b <;> try (simp [TyArgs.modes] at modes)
    all_goals try (cases depth <;> rfl)
    all_goals cases depth <;> simp_all [Probe.holdsAt,Probe.step,TyArgs.modes]

/-- An arbitrary finite annotation preserves agreement of the two views.
In particular every invariant argument in the annotation is admissible,
including nested arguments and those inside domains or shadowed fields. -/
theorem annotation_mirrored {n : Nat} (x : Assignment n)
    (params : ∀ i, Mirrored (x .producer i) (x .demand i))
    (a : AnnotationTy (Fin n)) : Mirrored ((a.toTy .producer).subst x) ((a.toTy .demand).subst x) := by
  induction a using AnnotationTy.rec
    (motive_2 := fun fs => FieldsMirrored (fieldView x .producer fs) (fieldView x .demand fs))
    (motive_3 := fun as => ArgsMirrored (argView x .producer as) (argView x .demand as))
    (motive_4 := fun a => Mirrored (positive x a.2) (negative x a.2))
    (motive_5 := fun a => Mirrored (positive x a.2) (negative x a.2))
  case param i => exact params i
  case arrow d c hd hc => exact arrowMirrored hd hc
  case record fs ih => exact recordMirrored ih
  case applied f as ih => exact appliedMirrored f ih
  case cons head tail hh ht => exact fieldsCons head.1 hh ht
  case cons head tail hh ht =>
    rcases head with ⟨v,a⟩
    cases v
    · exact covMirrored hh ht
    · exact contraMirrored hh ht
    · exact invMirrored hh ht
    · exact unusedMirrored ht
  case nil =>
    exact ⟨trivial,trivial,fun _ depth _ _ => by cases depth <;> rfl⟩
  case nil =>
    exact ⟨trivial,trivial,rfl,fun _ depth _ _ => by cases depth <;> rfl⟩
  all_goals try (rename_i _ _ ih; exact ih)
  all_goals
    exact ⟨trivial,trivial,fun _ depth q => by cases depth <;> cases q <;> rfl⟩

/-- One valid concrete instance is enough for a returned signature scheme.
Both views of the same quantified name use this one type. -/
private def intViews (n : Nat) : Assignment n := fun _ _ => .int

private theorem ints_mirrored (n : Nat) (i : Fin n) :
    Mirrored (intViews n .producer i) (intViews n .demand i) :=
  ⟨trivial,trivial,fun _ depth test => by cases depth <;> cases test <;> rfl⟩

private def signatureScheme (s : Signature) : Scheme :=
  ⟨s.parameters,[],s.body.toTy .producer⟩

theorem signature_inhabited (s : Signature) : ∃ t, s.Instance t := by
  let x := intViews s.parameters
  have ready := annotation_mirrored x (ints_mirrored s.parameters) s.body
  refine ⟨positive x s.body,ready.1,x,(fun i => ?_),(fun _ mem => nomatch mem),rfl⟩
  exact ⟨(ints_mirrored _ i).2.1,(ints_mirrored _ i).1,
    fun c d q h => ((ints_mirrored _ i).2.2 c d q).mp h⟩

private def literalScheme (value : Literal) : Scheme :=
  ⟨0,[],match value with | .int _ => .int | .bool _ => .bool | .unit => .unit⟩

/-- First executable v2 fragment. Each constructor occurrence exposes one
whole polymorphic signature, including the same argument name in its
payloads and its result. Other expression forms are not handled yet. -/
def infer (env : Env) (e : Expr) : Except InferError Scheme :=
  match e with
  | .lit value => .ok (literalScheme value)
  | .var i => match env.locals[i]? with
    | some s => .ok (signatureScheme s)
    | none => .error .untypable
  | .ctor family tag =>
    match env.enums[family]? with
    | none => .error .untypable
    | some decl => match decl.constructors[tag]? with
      | none => .error .untypable
      | some args => .ok (signatureScheme (decl.signature family args))
  | _ => .error .untypable

private def literalType : Literal → MonoTy
  | .int _ => .int
  | .bool _ => .bool
  | .unit => .unit

private theorem literal_valid (value : Literal) : (literalType value).Valid := by
  cases value <;> trivial

private theorem literal_typing (env : Env) (value : Literal) :
    Typing env (.lit value) (literalType value) := by
  cases value <;> exact LocalTyping.lit

private theorem literal_instance (value : Literal) :
    (literalScheme value).Instance (literalType value) := by
  refine ⟨literal_valid value,fun _ i => Fin.elim0 i,fun i => Fin.elim0 i,
    (fun _ mem => nomatch mem),?_⟩
  cases value <;> rfl

private theorem literal_instance_only (value : Literal) (ty : MonoTy)
    (inst : (literalScheme value).Instance ty) : ty = literalType value := by
  obtain ⟨_,_,_,_,eq⟩ := inst
  rw [← eq]
  cases value <;> rfl

private theorem lookup_signature {env : Env} {i : Nat} {s : Signature}
    (h : env.locals[i]? = some s) :
    (env.locals.map Binding.signature)[i]? = some (.signature s) := by
  rw [List.getElem?_map,h]
  rfl

theorem infer_sound : Sound infer := by
  intro env e scheme got
  cases e <;> try (simp [infer] at got)
  case var i =>
    cases h : env.locals[i]? with
    | none => simp [h] at got
    | some s =>
      have eq : signatureScheme s = scheme := by simpa [infer,h] using got
      subst scheme
      exact ⟨signature_inhabited s,fun t inst => .var (lookup_signature h) (.signature inst)⟩
  case lit value =>
    have eq : literalScheme value = scheme := by simpa [infer] using got
    subst scheme
    refine ⟨⟨_,literal_instance value⟩,fun t h => ?_⟩
    rw [literal_instance_only value t h]
    exact literal_typing env value
  case ctor family tag =>
    cases hh : env.enums[family]? with
    | none => simp [hh] at got
    | some decl =>
      cases ht : decl.constructors[tag]? with
      | none => simp [hh,ht] at got
      | some args =>
        have eq : signatureScheme (decl.signature family args) = scheme := by
          simpa [infer,hh,ht] using got
        subst scheme
        exact ⟨signature_inhabited _,fun t inst => .ctor hh ht inst⟩

private theorem subRefl (t : MonoTy) (valid : t.Valid) : Subtype t t :=
  ⟨valid,valid,fun _ _ h => h⟩

private theorem subTrans {a b c : MonoTy} (first : Subtype a b) (second : Subtype b c) :
    Subtype a c := ⟨first.1,second.2.1,fun _ _ h => first.2.2 _ _ (second.2.2 _ _ h)⟩

/-- These are the implemented source forms, not a proviso added to main. -/
def Atomic : Expr → Prop
  | .lit _ | .var _ | .ctor _ _ => True
  | _ => False

private def AtomCoverage (env : Env) (e : Expr) : {p : Polarity} → Ty Empty p → Prop
  | .producer, target => Atomic e →
    ∃ scheme u, infer env e = .ok scheme ∧ scheme.Instance u ∧ Subtype u target
  | .demand, _ => True

private theorem noAtomCoverage {env : Env} {e : Expr} {p : Polarity} {t : Ty Empty p}
    (h : ¬ Atomic e) : AtomCoverage env e t := by
  cases p
  · exact fun yes => False.elim (h yes)
  · exact True.intro

/-- Invert all producer weakenings, then use the exact atom declaration.
At a constructor, the target is above an instance of the *whole* original
signature, so no payload may pick an independent center. -/
private theorem atomCoverage {env : Env} {ctx : List Binding} {e : Expr}
    {p : Polarity} {t : Ty Empty p} (typed : LocalTyping env.enums ctx e t) :
    ctx = env.locals.map Binding.signature → AtomCoverage env e t := by
  induction typed using LocalTyping.rec
    (motive_2 := fun _ {_} _ _ => True) (motive_3 := fun _ _ _ _ => True)
    (motive_4 := fun _ _ _ _ _ => True)
  all_goals try (intros; exact True.intro)
  case var p ctx i b t found typing _ =>
    intro eq
    subst ctx
    cases p
    · intro _
      rw [List.getElem?_map] at found
      cases h : env.locals[i]? with
      | none => simp [h] at found
      | some s =>
        have bind : Binding.signature s = b := by simpa [h] using found
        subst b
        cases typing with
        | signature inst =>
          exact ⟨signatureScheme s,t,by simp [infer,h],inst,subRefl _ inst.1⟩
    · exact True.intro
  case lit _ value =>
    intro _ _
    cases value <;> exact ⟨_,_,rfl,literal_instance _,subRefl _ (literal_valid _)⟩
  case ctor _ family tag decl args t found tagExists inst =>
    intro _ _
    exact ⟨signatureScheme (decl.signature family args),t,
      by simp [infer,found,tagExists],inst,subRefl _ inst.1⟩
  case subsume _ e _ _ _ step ih =>
    intro ctx ran
    obtain ⟨s,u,ret,inst,low⟩ := ih ctx ran
    exact ⟨s,u,ret,inst,subTrans low step⟩
  all_goals intro _; apply noAtomCoverage; simp [Atomic]
  all_goals
    first
    | intro _ h; contradiction
    | intro _; split <;> trivial

theorem infer_atomic_principal (env : Env) (expr : Expr) (target : MonoTy)
    (atom : Atomic expr) (typed : Typing env expr target) :
    ∃ scheme instanceType, infer env expr = .ok scheme ∧
      scheme.Instance instanceType ∧ Subtype instanceType target :=
  atomCoverage typed rfl atom

theorem infer_atomic_complete (env : Env) (expr : Expr) (target : MonoTy)
    (atom : Atomic expr) (typed : Typing env expr target) :
    ∃ scheme, infer env expr = .ok scheme := by
  obtain ⟨s,_,ret,_,_⟩ := infer_atomic_principal env expr target atom typed
  exact ⟨s,ret⟩

namespace Applied

/-- Transfer each supplied slot observation at the exact ambient table.
The consumer's observation is read without casts, while invariant
endpoints themselves carry independently quantified tables. -/
def SlotTests (casts : CastTable) (actual : TyArgs Empty .producer)
    (want : TyArgs Empty .demand) : Prop :=
  ∀ depth index test, slotHolds CastTable.empty depth want index test →
    slotHolds casts depth actual index test

private theorem appliedHead {p : Polarity} (t : CastTable) (n : Nat)
    (family expected : Nat) (a : TyArgs Empty p) (modes : List Variance) :
    Probe.holdsAt t n (.tycon family a) (.applied expected modes) ↔
      a.modes ≠ [] ∧ family = expected ∧ a.modes = modes := by
  cases a <;> cases n <;> simp [Probe.holdsAt,Probe.step,TyArgs.modes]

private theorem otherProbes {p : Polarity} (a : TyArgs Empty p)
    (nonempty : a.modes ≠ []) (f : Nat) (t : CastTable) (n : Nat) (q : Probe)
    (h : Probe.holdsAt t n (.tycon f a) q) :
    q = .trivial ∨ (∃ g modes, q = .applied g modes) ∨ ∃ g i test, q = .slot g i test := by
  cases q
  all_goals first
    | exact .inl rfl
    | exact .inr (.inl ⟨_,_,rfl⟩)
    | exact .inr (.inr ⟨_,_,_,rfl⟩)
    | cases a <;> cases n <;> simp_all [Probe.holdsAt,Probe.step,TyArgs.modes]

/-- For a genuinely applied head, validity, resolved identity and the
positionwise tests are necessary and sufficient. This intentionally
does not change the nullary-head casting rules. -/
theorem accepts_iff (casts : CastTable) (family expected : Nat)
    (actual : TyArgs Empty .producer) (wanted : TyArgs Empty .demand)
    (used : wanted.modes ≠ []) :
    Accepts casts (.tycon family actual) (.tycon expected wanted) ↔
      actual.Valid ∧ wanted.Valid ∧ family = expected ∧
        actual.modes = wanted.modes ∧ SlotTests casts actual wanted := by
  constructor
  · rintro ⟨ok,well,read⟩
    have head := (appliedHead casts 0 family expected actual wanted.modes).mp
      (read 0 (.applied expected wanted.modes)
        ((appliedHead CastTable.empty 0 expected expected wanted wanted.modes).mpr ⟨used,rfl,rfl⟩))
    refine ⟨ok,well,head.2.1,head.2.2,fun depth idx probe ask => ?_⟩
    have input := (slotFamily CastTable.empty depth wanted expected expected idx probe).mpr ⟨rfl,ask⟩
    exact ((slotFamily casts depth actual family expected idx probe).mp
      (read depth (.slot expected idx probe) input)).2
  · rintro ⟨ok,well,head,modes,slots⟩
    refine ⟨ok,well,fun n q read => ?_⟩
    rcases otherProbes wanted used expected CastTable.empty n q read with rfl | ⟨g,m,rfl⟩ | ⟨g,i,p,rfl⟩
    · cases n <;> trivial
    · have required := (appliedHead CastTable.empty n expected g wanted m).mp read
      exact (appliedHead casts n family g actual m).mpr
        ⟨modes.symm ▸ used,head.trans required.2.1,modes.trans required.2.2⟩
    · have required := (slotFamily CastTable.empty n wanted expected g i p).mp read
      exact (slotFamily casts n actual family g i p).mpr
        ⟨head.trans required.1,slots n i p required.2⟩

private theorem covZero (t : CastTable) (d : Nat) {p : Polarity}
    (a : Ty Empty p) (as : TyArgs Empty p) (q : Probe) :
    slotHolds t d (.cov a as) 0 (.output q) ↔ Probe.holdsAt t d a q := by
  cases d <;> simp [slotHolds,Probe.holdsAt,Probe.step]

/-- The covariant payload transfers exactly the ordinary cast-sensitive
observations, then passes the remaining tests to the common tail. -/
theorem cov_iff (casts : CastTable) (a : MonoTy) (b : Demand)
    (as : TyArgs Empty .producer) (bs : TyArgs Empty .demand) :
    SlotTests casts (.cov a as) (.cov b bs) ↔
      (∀ d q, Probe.holdsAt CastTable.empty d b q → Probe.holdsAt casts d a q) ∧
        SlotTests casts as bs := by
  constructor
  · intro read
    refine ⟨fun d q h => (covZero casts d a as q).mp
      (read d 0 (.output q) ((covZero CastTable.empty d b bs q).mpr h)),
      fun d i q h => ((succSlot casts d as i q).1 a).mp
        (read d (i+1) q (((succSlot CastTable.empty d bs i q).1 b).mpr h))⟩
  · rintro ⟨front,tail⟩ depth idx test ask
    cases idx with
    | zero =>
      cases test with
        | output q =>
          exact (covZero casts depth a as q).mpr
            (front depth q ((covZero CastTable.empty depth b bs q).mp ask))
        | _ => cases depth <;> simp [slotHolds,Probe.holdsAt,Probe.step] at ask
    | succ idx =>
      exact ((succSlot casts depth as idx test).1 a).mpr
          (tail depth idx test (((succSlot CastTable.empty depth bs idx test).1 b).mp ask))

/-- One contravariant slot checks its argument one level down. Expressing
this pointwise in depth does not silently replace it by comparison only
after taking the intersection over all depths. -/
def InputAt (casts : CastTable) (depth : Nat) (value : MonoTy)
    {p : Polarity} (requirement : Ty Empty p) : Prop :=
  ∀ probe, Probe.holdsAt CastTable.empty depth requirement probe →
    Probe.holdsAt casts depth value probe

private theorem contraZero (t : CastTable) (d : Nat) {p : Polarity}
    (a : Ty Empty p.flip) (as : TyArgs Empty p) (v : MonoTy) :
    slotHolds t (d+1) (.contra a as) 0 (.input v) ↔ InputAt t d v a := by
  change (0 = 0 ∧ InputAt t d v a) ↔ _
  simp

theorem contra_iff (casts : CastTable) (a : Demand) (b : MonoTy)
    (as : TyArgs Empty .producer) (bs : TyArgs Empty .demand) :
    SlotTests casts (.contra a as) (.contra b bs) ↔
      (∀ d v, InputAt CastTable.empty d v b → InputAt casts d v a) ∧
        SlotTests casts as bs := by
  constructor
  · intro read
    refine ⟨fun d v h => (contraZero (p := .producer) casts d a as v).mp
      (read (d+1) 0 (.input v) ((contraZero (p := .demand) CastTable.empty d b bs v).mpr h)),
      fun d i q h => ((succSlot casts d as i q).2.1 a).mp
        (read d (i+1) q (((succSlot CastTable.empty d bs i q).2.1 b).mpr h))⟩
  · rintro ⟨front,tail⟩ depth idx test ask
    cases idx with
    | zero =>
      cases test with
        | input v =>
          cases depth with
          | zero => exact ⟨rfl,trivial⟩
          | succ d =>
            exact (contraZero (p := .producer) casts d a as v).mpr
              (front d v ((contraZero (p := .demand) CastTable.empty d b bs v).mp ask))
        | _ => cases depth <;> simp [slotHolds,Probe.holdsAt,Probe.step] at ask
    | succ idx =>
      exact ((succSlot casts depth as idx test).2.1 a).mpr
          (tail depth idx test (((succSlot CastTable.empty depth bs idx test).2.1 b).mp ask))

/-- One invariant slot emits precisely the two crossed endpoint checks.
The table carried by the slot is independent of the ambient cast table.
The theorem works at any slot by the tail recursion, even when both
endpoints themselves contain applied types. -/
theorem inv_iff (casts : CastTable) (a c : MonoTy) (b d : Demand)
    (as : TyArgs Empty .producer) (bs : TyArgs Empty .demand) :
    SlotTests casts (.inv a b as) (.inv c d bs) ↔
      (∀ table, Guarantees table a d) ∧ (∀ table, Guarantees table c b) ∧
        SlotTests casts as bs := by
  constructor
  · intro slots
    refine ⟨?_,?_,fun n i q h => ((succSlot casts n as i q).2.2.1 a b).mp
      (slots n (i+1) q (((succSlot CastTable.empty n bs i q).2.2.1 c d).mpr h))⟩
    · intro t n q h
      have read := slots n 0 (.upper t q)
      cases n <;> exact (read ⟨rfl,h⟩).2
    · intro t n q h
      apply Classical.byContradiction
      intro fail
      have read := slots n 0 (.lower t q)
      cases n <;> exact (read ⟨rfl,fail⟩).2 h
  · rintro ⟨forward,back,tail⟩ n idx test ask
    cases idx with
    | zero =>
      cases test with
        | upper table probe =>
          have h := forward table n probe
          cases n <;> exact ⟨rfl,h ask.2⟩
        | lower table probe =>
          have h := back table n probe
          cases n <;> exact ⟨rfl,fun supplied => ask.2 (h supplied)⟩
        | _ => cases n <;> simp [slotHolds,Probe.holdsAt,Probe.step] at ask
    | succ idx =>
      exact ((succSlot casts n as idx test).2.2.1 a b).mpr
          (tail n idx test (((succSlot CastTable.empty n bs idx test).2.2.1 c d).mp ask))

theorem unused_iff (casts : CastTable)
    (as : TyArgs Empty .producer) (bs : TyArgs Empty .demand) :
    SlotTests casts (.unused as) (.unused bs) ↔ SlotTests casts as bs := by
  constructor
  · intro read n i q h
    exact (succSlot casts n as i q).2.2.2.mp
      (read n (i+1) q ((succSlot CastTable.empty n bs i q).2.2.2.mpr h))
  · intro read n i q h
    cases i with
    | zero =>
      cases n <;> cases q <;> simp [slotHolds,Probe.holdsAt,Probe.step] at h
    | succ i =>
      exact (succSlot casts n as i q).2.2.2.mpr
          (read n i q ((succSlot CastTable.empty n bs i q).2.2.2.mp h))

theorem nil_holds (casts : CastTable) :
    SlotTests casts .nil .nil := by
  intro n _ _ h
  cases n <;> simp [slotHolds,Probe.holdsAt,Probe.step] at h

end Applied

#print axioms annotation_mirrored
#print axioms signature_inhabited
#print axioms infer
#print axioms infer_sound
#print axioms infer_atomic_principal
#print axioms infer_atomic_complete
#print axioms Applied.accepts_iff
#print axioms Applied.inv_iff
#print axioms Applied.cov_iff
#print axioms Applied.contra_iff
#print axioms Applied.unused_iff

end Yulang.Goal.Impl
