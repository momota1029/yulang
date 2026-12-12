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

/-- At the empty cast table the universal contravariant argument test
reduces to one comparison, at all depths. Use the required-side input
itself as a test type; any other matching argument follows by composing
the two depth-indexed transfers. -/
theorem contra_empty_iff (a : Demand) (b : MonoTy)
    (as : TyArgs Empty .producer) (bs : TyArgs Empty .demand) :
    SlotTests CastTable.empty (.contra a as) (.contra b bs) ↔
      Guarantees CastTable.empty b a ∧ SlotTests CastTable.empty as bs := by
  constructor
  · intro h
    obtain ⟨head,tail⟩ := (contra_iff CastTable.empty a b as bs).mp h
    exact ⟨fun n => head n b (fun _ obs => obs),tail⟩
  · rintro ⟨edge,tail⟩
    exact (contra_iff CastTable.empty a b as bs).mpr
      ⟨fun n _ premise q obs => premise q (edge n q obs),tail⟩

end Applied

namespace Centers

private theorem union_observes {c : CastTable} {d : Nat} {q : Probe} {a b : MonoTy} :
    Probe.holdsAt c d (.union a b) q ↔
      Probe.holdsAt c d a q ∧ Probe.holdsAt c d b q := by
  cases d <;> cases q <;> first | rfl | simp [Probe.holdsAt,Probe.step]

private theorem inter_observes {c : CastTable} {d : Nat} {q : Probe} {a b : Demand} :
    Probe.holdsAt c d (.inter a b) q ↔
      Probe.holdsAt c d a q ∨ Probe.holdsAt c d b q := by
  cases d <;> cases q <;> first | rfl | simp [Probe.holdsAt,Probe.step]

/-- A single resolved name has one pair of polar views across all its
bounds. The packed row requires exactly the same assignment, not a
pairwise overlap witness that can change from one row to the next. -/
theorem within_merge_iff {n : Nat} (x : Assignment n) (name : Fin n)
    (a c : MonoTy) (b d : Demand) :
    x.Within name (.union a c) (.inter b d) ↔
      x.Within name a b ∧ x.Within name c d := by
  constructor
  · rintro ⟨⟨va,vc⟩,⟨vb,vd⟩,fits⟩
    refine ⟨⟨va,vb,?_⟩,⟨vc,vd,?_⟩⟩
    · intro t
      obtain ⟨lower,agree,upper⟩ := fits t
      exact ⟨fun n q h => (union_observes.mp (lower n q h)).1,agree,
        fun n q h => upper n q (inter_observes.mpr (.inl h))⟩
    · intro t
      obtain ⟨lower,agree,upper⟩ := fits t
      exact ⟨fun n q h => (union_observes.mp (lower n q h)).2,agree,
        fun n q h => upper n q (inter_observes.mpr (.inr h))⟩
  · rintro ⟨⟨va,vb,ab⟩,⟨vc,vd,cd⟩⟩
    refine ⟨⟨va,vc⟩,⟨vb,vd⟩,fun table => ?_⟩
    obtain ⟨la,agree,rb⟩ := ab table
    obtain ⟨lc,_,rd⟩ := cd table
    refine ⟨fun n q h => union_observes.mpr ⟨la n q h,lc n q h⟩,agree,?_⟩
    intro n q h
    rcases inter_observes.mp h with h | h
    · exact rb n q h
    · exact rd n q h

private def Holds {n : Nat} (x : Assignment n) : Bound (Fin n) → Prop
  | .subtype a b => Subtype (a.subst x) (b.subst x)
  | .accepts a b => Accepts CastTable.empty (a.subst x) (b.subst x)
  | .within i a b => x.Within i (a.subst x) (b.subst x)

private def HoldsAll {n : Nat} (x : Assignment n) (rows : List (Bound (Fin n))) : Prop :=
  ∀ row ∈ rows, Holds x row

private theorem holds_cons {n : Nat} (x : Assignment n) (r : Bound (Fin n))
    (rs : List (Bound (Fin n))) :
    HoldsAll x (r::rs) ↔ Holds x r ∧ HoldsAll x rs := by
  constructor
  · intro h
    exact ⟨h r (.head _),fun b m => h b (.tail _ m)⟩
  · rintro ⟨first,rest⟩ b m
    rcases List.mem_cons.mp m with rfl | tail
    · exact first
    · exact rest b tail

private theorem holds_merged {n : Nat} (x : Assignment n) (name : Fin n)
    (a c : Ty (Fin n) .producer) (b d : Ty (Fin n) .demand) :
    Holds x (.within name (.union a c) (.inter b d)) ↔
      Holds x (.within name a b) ∧ Holds x (.within name c d) :=
  within_merge_iff x name (a.subst x) (c.subst x) (b.subst x) (d.subst x)

private def insertWithin {n : Nat} (name : Fin n) (lower : Ty (Fin n) .producer)
    (upper : Ty (Fin n) .demand) : List (Bound (Fin n)) → List (Bound (Fin n))
  | [] => [.within name lower upper]
  | (.within j a b)::rest =>
    if name = j then .within j (.union lower a) (.inter upper b)::rest
    else .within j a b::insertWithin name lower upper rest
  | row::rest => row::insertWithin name lower upper rest

/-- Merge only explicitly shared names. Ordinary producer/demand rows and
bounds on different names remain separate. This phase is terminating
structural list recursion, with no arbitrary merge cap. -/
def normalizeRows {n : Nat} : List (Bound (Fin n)) → List (Bound (Fin n))
  | [] => []
  | (.within i a b)::rest => insertWithin i a b (normalizeRows rest)
  | row::rest => row::normalizeRows rest

private theorem insert_exact {n : Nat} (x : Assignment n) (name : Fin n)
    (lo : Ty (Fin n) .producer) (hi : Ty (Fin n) .demand) (rows : List (Bound (Fin n))) :
    HoldsAll x (insertWithin name lo hi rows) ↔
      Holds x (.within name lo hi) ∧ HoldsAll x rows := by
  induction rows with
  | nil => simp only [insertWithin,holds_cons]
  | cons row rest ih =>
    cases row with
    | subtype a b => simp [insertWithin,holds_cons,ih,and_left_comm]
    | accepts a b => simp [insertWithin,holds_cons,ih,and_left_comm]
    | within i a b =>
      by_cases same : name = i
      · subst i
        simp [insertWithin,holds_cons,holds_merged,and_assoc]
      · simp [insertWithin,same,holds_cons,ih,and_left_comm]

private theorem normalize_rows_exact {n : Nat} (x : Assignment n)
    (rows : List (Bound (Fin n))) :
    HoldsAll x (normalizeRows rows) ↔ HoldsAll x rows := by
  induction rows with
  | nil => rfl
  | cons row rest ih =>
    cases row with
    | subtype a b => simp [normalizeRows,holds_cons,ih]
    | accepts a b => simp [normalizeRows,holds_cons,ih]
    | within i a b => simp [normalizeRows,insert_exact,holds_cons,ih]

/-- A purely local constraint transformation: no names or type-body
observations change, and every closed instance is preserved in both
directions, with its original coherent assignment. -/
def normalizeScheme (s : Scheme) : Scheme :=
  ⟨s.parameters,normalizeRows s.bounds,s.body⟩

theorem normalize_scheme_instance_iff (s : Scheme) (t : MonoTy) :
    (normalizeScheme s).Instance t ↔ s.Instance t := by
  constructor
  · rintro ⟨valid,x,coherent,rows,result⟩
    have before : HoldsAll x (normalizeRows s.bounds) := by
      intro r mem
      cases r <;> exact rows _ mem
    have after := (normalize_rows_exact x s.bounds).mp before
    refine ⟨valid,x,coherent,?_,result⟩
    intro r mem
    cases r <;> exact after _ mem
  · rintro ⟨valid,x,coherent,rows,result⟩
    have before : HoldsAll x s.bounds := by
      intro r mem
      cases r <;> exact rows _ mem
    have after := (normalize_rows_exact x s.bounds).mpr before
    refine ⟨valid,x,coherent,?_,result⟩
    intro r mem
    cases r <;> exact after _ mem

/-- The name list records only explicit centre bounds. -/
def names {n : Nat} : List (Bound (Fin n)) → List (Fin n)
  | [] => []
  | .within i _ _ :: rest => i :: names rest
  | _ :: rest => names rest

private theorem insert_names {n : Nat} (name : Fin n) (a : Ty (Fin n) .producer)
    (b : Ty (Fin n) .demand) (rows : List (Bound (Fin n))) :
    names (insertWithin name a b rows) =
      if name ∈ names rows then names rows else names rows ++ [name] := by
  induction rows with
  | nil => simp [insertWithin,names]
  | cons row rest ih =>
    cases row with
    | subtype s t => exact ih
    | accepts s t => exact ih
    | within i lo hi =>
      by_cases same : name = i
      · subst i
        simp [insertWithin,names]
      · by_cases exists_ : name ∈ names rest <;>
          simp [insertWithin,names,ih,same,exists_]

/-- Every centre name appears in at most one output constraint. -/
theorem normalize_names_unique {n : Nat} (rows : List (Bound (Fin n))) :
    (names (normalizeRows rows)).Nodup := by
  induction rows with
  | nil => exact List.nodup_nil
  | cons row rest ih =>
    cases row with
    | subtype a b => exact ih
    | accepts a b => exact ih
    | within i a b =>
      rw [normalizeRows,insert_names]
      split
      · exact ih
      · rename_i absent
        refine List.nodup_append.mpr ⟨ih,by simp,?_⟩
        intro name seen other found eq
        have right := List.mem_singleton.mp found
        exact absent (eq.trans right ▸ seen)

end Centers

namespace Application

/-- Apply a substitution under every side of an invariant interval. In
particular both interval endpoints use the same renaming function. -/
private theorem subst_comp {α β γ : Type} (first : (p : Polarity) → α → Ty β p)
    (last : (p : Polarity) → β → Ty γ p) {p : Polarity} (t : Ty α p) :
    (t.subst first).subst last = t.subst (fun q a => (first q a).subst last) := by
  apply Ty.rec
    (motive_1 := fun _ u => (u.subst first).subst last = u.subst (fun q a => (first q a).subst last))
    (motive_2 := fun _ u => (u.subst first).subst last = u.subst (fun q a => (first q a).subst last))
    (motive_3 := fun _ u => (u.subst first).subst last = u.subst (fun q a => (first q a).subst last))
    (t := t)
  all_goals intros <;> simp_all only [Ty.subst,TyArgs.subst,RecordTy.subst]

private def rename {α β : Type} (f : α → β) {p : Polarity} (t : Ty α p) : Ty β p :=
  t.subst (fun _ i => .param (f i))

private def mapBound {n m : Nat} (f : Fin n → Fin m) : Bound (Fin n) → Bound (Fin m)
  | .subtype a b => .subtype (rename f a) (rename f b)
  | .accepts a b => .accepts (rename f a) (rename f b)
  | .within i a b => .within (f i) (rename f a) (rename f b)

private theorem subst_rename {n m : Nat} (f : Fin n → Fin m)
    (a : Assignment m) {p : Polarity} (t : Ty (Fin n) p) :
    (rename f t).subst a = t.subst (fun q i => a q (f i)) := by
  simpa only [rename,Ty.subst] using subst_comp (fun _ i => .param (f i)) a t

private theorem holds_renamed {n m : Nat} (f : Fin n → Fin m)
    (x : Assignment m) (b : Bound (Fin n)) :
    Centers.Holds x (mapBound f b) ↔ Centers.Holds (fun q i => x q (f i)) b := by
  cases b <;> simp [Centers.Holds,mapBound,subst_rename,Assignment.Within]

private def left (m : Nat) {n : Nat} (i : Fin n) : Fin (n+m) := i.castAdd m
private def right (n : Nat) {m : Nat} (i : Fin m) : Fin (n+m) := i.natAdd n

/-- Separate the two children's fresh variable sets. The left side contains
the domain and result under the same renaming; the right side contains
the argument and its own interval centres. -/
def packet (f a : Scheme) (dom : Ty (Fin f.parameters) .demand)
    (out : Ty (Fin f.parameters) .producer) : Scheme :=
  let l := left (n := f.parameters) a.parameters
  let r := right (m := a.parameters) f.parameters
  ⟨f.parameters+a.parameters,
    .accepts (rename r a.body) (rename l dom) ::
      f.bounds.map (mapBound l) ++ a.bounds.map (mapBound r),
    rename l out⟩

private def join {n m : Nat} (l : Assignment n) (r : Assignment m) : Assignment (n+m) :=
  fun p i =>
    if lt : i.val < n then l p ⟨i.val,lt⟩
    else r p ⟨i.val-n,by have h := i.isLt; omega⟩

private theorem join_left {n m : Nat} (l : Assignment n) (r : Assignment m) :
    (fun p i => join l r p (left m i)) = l := by
  funext p i
  simp [join,left,i.isLt]

private theorem join_right {n m : Nat} (l : Assignment n) (r : Assignment m) :
    (fun p i => join l r p (right n i)) = r := by
  funext p i
  have h : ¬ n + i.val < n := by omega
  simp [join,right,h]

private theorem join_coherent {n m : Nat} (l : Assignment n) (r : Assignment m)
    (hl : Coherent l) (hr : Coherent r) : Coherent (join l r) := by
  intro i
  by_cases low : i.val < n
  · simpa [join,low] using hl ⟨i.val,low⟩
  · simpa [join,low] using hr ⟨i.val-n,by have h := i.isLt; omega⟩

/-- Every packet instance comes from two independent original scheme
instances and the exact empty-table argument condition. The parameter
sets are disjoint across children, not split within a child. -/
theorem packet_projects (f a : Scheme) (dom : Ty (Fin f.parameters) .demand)
    (out : Ty (Fin f.parameters) .producer) (arrow : f.body = .arrow dom out)
    (t : MonoTy) (inst : (packet f a dom out).Instance t) :
    ∃ input : Demand, ∃ actual : MonoTy, f.Instance (.arrow input t) ∧
      a.Instance actual ∧ Accepts CastTable.empty actual input := by
  obtain ⟨tv,x,coherent,rows,ret⟩ := inst
  change Assignment (f.parameters+a.parameters) at x
  let l := left (n := f.parameters) a.parameters
  let r := right (m := a.parameters) f.parameters
  let L : Assignment f.parameters := fun p i => x p (l i)
  let R : Assignment a.parameters := fun p i => x p (r i)
  have value : out.subst L = t := (subst_rename l x out).symm.trans ret
  have bound (b : Bound (Fin (f.parameters+a.parameters)))
      (hb : b ∈ (packet f a dom out).bounds) : Centers.Holds x b := by
    cases b <;> exact rows _ hb
  have demand : Accepts CastTable.empty (a.body.subst R) (dom.subst L) := by
    have input := bound (.accepts (rename r a.body) (rename l dom)) List.mem_cons_self
    change Accepts CastTable.empty ((rename r a.body).subst x) ((rename l dom).subst x) at input
    rw [subst_rename r x a.body,subst_rename l x dom] at input
    exact input
  refine ⟨dom.subst L,a.body.subst R,?_,?_,demand⟩
  · refine ⟨⟨demand.2.1,tv⟩,L,(fun i => coherent (l i)),?_,?_⟩
    · intro b mem
      have seen := bound (mapBound l b)
        (List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_map_of_mem mem)))
      have old := (holds_renamed l x b).mp seen
      cases b <;> exact old
    · rw [arrow]
      change Ty.arrow (dom.subst L) (out.subst L) = Ty.arrow (dom.subst L) t
      rw [value]
  · refine ⟨demand.1,R,(fun i => coherent (r i)),?_,rfl⟩
    intro b mem
    have seen := bound (mapBound r b)
      (List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_map_of_mem mem)))
    have old := (holds_renamed r x b).mp seen
    cases b <;> exact old

/-- The converse recombines the exact two witnesses. In particular a
within bound on either child is checked at that child's original
centre, even when both children originally named their centre zero. -/
theorem packet_lifts (f a : Scheme) (dom : Ty (Fin f.parameters) .demand)
    (out : Ty (Fin f.parameters) .producer) (arrow : f.body = .arrow dom out)
    (input : Demand) (actual t : MonoTy)
    (hf : f.Instance (.arrow input t)) (ha : a.Instance actual)
    (fit : Accepts CastTable.empty actual input) : (packet f a dom out).Instance t := by
  obtain ⟨valid,L,hl,rl,eqL⟩ := hf
  obtain ⟨_,R,hr,rr,eqR⟩ := ha
  rw [arrow] at eqL
  change Ty.arrow (dom.subst L) (out.subst L) = Ty.arrow input t at eqL
  injection eqL with _ il ol
  let x := join L R
  have readL := join_left L R
  have readR := join_right L R
  refine ⟨valid.2,x,join_coherent L R hl hr,?_,?_⟩
  · intro b mem
    have ok : Centers.Holds x b := by
      rcases List.mem_cons.mp mem with first | rest
      · subst b
        change Accepts CastTable.empty ((rename (right f.parameters) a.body).subst x)
          ((rename (left a.parameters) dom).subst x)
        rw [subst_rename,subst_rename,readR,readL,eqR,il]
        exact fit
      · rcases List.mem_append.mp rest with l | r
        · obtain ⟨orig,leftMem,rfl⟩ := List.mem_map.mp l
          apply (holds_renamed (left a.parameters) x orig).mpr
          rw [readL]
          cases orig <;> exact rl _ leftMem
        · obtain ⟨orig,rightMem,rfl⟩ := List.mem_map.mp r
          apply (holds_renamed (right f.parameters) x orig).mpr
          rw [readR]
          cases orig <;> exact rr _ rightMem
    cases b <;> exact ok
  · change ((rename (left a.parameters) out).subst x) = t
    rw [subst_rename,readL,ol]

/-- Emission does not claim nonemptiness. A later exact solver can check
the emitted rows; grouping same-centre rows changes no instances. -/
def emit (f a : Scheme) : Option Scheme :=
  match f.body with
  | .arrow dom out => some (Centers.normalizeScheme (packet f a dom out))
  | _ => none

theorem emit_instance_iff (f a s : Scheme) (h : emit f a = some s) (t : MonoTy) :
    s.Instance t ↔
      ∃ input : Demand, ∃ actual : MonoTy, f.Instance (.arrow input t) ∧
        a.Instance actual ∧ Accepts CastTable.empty actual input := by
  unfold emit at h
  split at h
  · rename_i dom out head
    cases h
    rw [Centers.normalize_scheme_instance_iff]
    exact ⟨packet_projects f a dom out head t,
      fun ⟨input,actual,left,right,fit⟩ => packet_lifts f a dom out head input actual t left right fit⟩
  · contradiction

theorem emitted_sound (env : Env) (fn arg : Expr) (f a result : Scheme)
    (emitted : emit f a = some result)
    (fp : ∀ t, f.Instance t → Typing env fn t)
    (ap : ∀ t, a.Instance t → Typing env arg t) :
    ∀ t, result.Instance t → Typing env (.app fn arg) t := by
  intro t inst
  obtain ⟨input,actual,ft,at_,fits⟩ := (emit_instance_iff f a result emitted t).mp inst
  exact LocalTyping.app (fp _ ft) (LocalTyping.check (ap _ at_) fits)

end Application

namespace DeferredCase

/-- A joined producer satisfies a consumer exactly when both arms do.
The demand is supplied only here; no invariant argument is identified
while the two lower bounds are joined. -/
theorem accepts_union (casts : CastTable) (a b : MonoTy) (d : Demand) :
    Accepts casts (.union a b) d ↔ Accepts casts a d ∧ Accepts casts b d := by
  constructor
  · rintro ⟨⟨va,vb⟩,vd,transfer⟩
    exact ⟨⟨va,vd,fun n q h => (Centers.union_observes.mp (transfer n q h)).1⟩,
      ⟨vb,vd,fun n q h => (Centers.union_observes.mp (transfer n q h)).2⟩⟩
  · rintro ⟨⟨va,vd,fa⟩,⟨vb,_,fb⟩⟩
    exact ⟨⟨va,vb⟩,vd,fun n q h => Centers.union_observes.mpr ⟨fa n q h,fb n q h⟩⟩

theorem left_below_join (a b : MonoTy) (aok : a.Valid) (bok : b.Valid) :
    Subtype a (.union a b) :=
  ⟨aok,⟨aok,bok⟩,fun c d h => ((accepts_union c a b d).mp h).1⟩

theorem right_below_join (a b : MonoTy) (aok : a.Valid) (bok : b.Valid) :
    Subtype b (.union a b) :=
  ⟨bok,⟨aok,bok⟩,fun c d h => ((accepts_union c a b d).mp h).2⟩

/-- The producer union is a true least upper bound for the transitive
all-table weakening relation. This is not transitivity of overlap. -/
theorem subtype_union_iff (a b t : MonoTy) :
    Subtype (.union a b) t ↔ Subtype a t ∧ Subtype b t := by
  constructor
  · intro h
    exact ⟨subTrans (left_below_join a b h.1.1 h.1.2) h,
      subTrans (right_below_join a b h.1.1 h.1.2) h⟩
  · rintro ⟨ha,hb⟩
    exact ⟨⟨ha.1,hb.1⟩,ha.2.1,fun c d hit =>
      (accepts_union c a b d).mpr ⟨ha.2.2 c d hit,hb.2.2 c d hit⟩⟩

private theorem widenArms {enums : List EnumDecl} {ctx : List Binding}
    {input output : MonoTy} {arms : List (Pattern × Expr)}
    (typed : ArmsTyping enums ctx input arms output) :
    ∀ target, Subtype output target → ArmsTyping enums ctx input arms target := by
  apply ArmsTyping.rec
    (motive_1 := fun _ _ {_} _ _ => True)
    (motive_2 := fun _ {_} _ _ => True)
    (motive_3 := fun _ _ _ _ => True)
    (motive_4 := fun Γ inp lines source _ =>
       ∀ dest, Subtype source dest → ArmsTyping enums Γ inp lines dest)
    (t := typed)
  all_goals try (intros; exact True.intro)
  case nil => intro _ _ _ _ _; exact .nil
  case cons =>
    intro _ _ _ _ _ _ _ binds head _ _ ih
    intro target below
    exact .cons binds (.subsume head below) (ih target below)

private theorem appendArms {enums : List EnumDecl} {ctx : List Binding}
    {input output : MonoTy} {arms : List (Pattern × Expr)}
    (typed : ArmsTyping enums ctx input arms output) :
    ∀ tail, ArmsTyping enums ctx input tail output →
      ArmsTyping enums ctx input (arms ++ tail) output := by
  apply ArmsTyping.rec
    (motive_1 := fun _ _ {_} _ _ => True)
    (motive_2 := fun _ {_} _ _ => True)
    (motive_3 := fun _ _ _ _ => True)
    (motive_4 := fun Γ input arms out _ =>
      ∀ t, ArmsTyping enums Γ input t out → ArmsTyping enums Γ input (arms ++ t) out)
    (t := typed)
  all_goals try (intros; exact True.intro)
  case nil => intro _ _ _ _ h; exact h
  case cons =>
    intro _ _ _ _ _ _ _ binds body _ _ ih
    intro tail suffix
    exact .cons binds body (ih tail suffix)

/-- Under the same fixed input and captured context, separate arm lists
can choose separate output types before a union is exposed. Binding
witnesses are unchanged and only the result typing is weakened. -/
theorem collect_arms {enums : List EnumDecl} {ctx : List Binding} {input a b : MonoTy}
    {lhs rhs : List (Pattern × Expr)}
    (av : a.Valid) (bv : b.Valid)
    (l : ArmsTyping enums ctx input lhs a) (r : ArmsTyping enums ctx input rhs b) :
    ArmsTyping enums ctx input (lhs ++ rhs) (.union a b) :=
  appendArms (widenArms l _ (left_below_join a b av bv)) _
    (widenArms r _ (right_below_join a b av bv))

/-- Keep the two arm results as a producer union and pool only their
own constraints. Names created independently in the two arms are
freshened apart. Shared input bindings must already be fixed. -/
def packet (l r : Scheme) : Scheme :=
  ⟨l.parameters+r.parameters,
    l.bounds.map (Application.mapBound (Application.left r.parameters)) ++
      r.bounds.map (Application.mapBound (Application.right l.parameters)),
    .union (Application.rename (Application.left r.parameters) l.body)
      (Application.rename (Application.right l.parameters) r.body)⟩

theorem packet_instance_iff (l r : Scheme) (t : MonoTy) :
    (packet l r).Instance t ↔
      ∃ a b, l.Instance a ∧ r.Instance b ∧ t = .union a b := by
  let li := Application.left (n := l.parameters) r.parameters
  let ri := Application.right (m := r.parameters) l.parameters
  constructor
  · rintro ⟨valid,x,good,rows,eq⟩
    change Assignment (l.parameters+r.parameters) at x
    let L : Assignment l.parameters := fun p i => x p (li i)
    let R : Assignment r.parameters := fun p i => x p (ri i)
    have body : .union (l.body.subst L) (r.body.subst R) = t := by
      change Ty.union ((Application.rename li l.body).subst x)
        ((Application.rename ri r.body).subst x) = t at eq
      rw [Application.subst_rename li x l.body,Application.subst_rename ri x r.body] at eq
      exact eq
    rw [← body] at valid
    have see (b : Bound (Fin (l.parameters+r.parameters))) (hb : b ∈ (packet l r).bounds) :
        Centers.Holds x b := by
      cases b <;> exact rows _ hb
    refine ⟨l.body.subst L,r.body.subst R,?_,?_,body.symm⟩
    · refine ⟨valid.1,L,(fun i => good (li i)),?_,rfl⟩
      intro b member
      have h := (Application.holds_renamed li x b).mp
        (see _ (List.mem_append_left _ (List.mem_map_of_mem member)))
      cases b <;> exact h
    · refine ⟨valid.2,R,(fun i => good (ri i)),?_,rfl⟩
      intro b member
      have h := (Application.holds_renamed ri x b).mp
        (see _ (List.mem_append_right _ (List.mem_map_of_mem member)))
      cases b <;> exact h
  · rintro ⟨a,b,⟨va,L,gL,rowsL,eqL⟩,⟨vb,R,gR,rowsR,eqR⟩,rfl⟩
    let x := Application.join L R
    have readL := Application.join_left L R
    have readR := Application.join_right L R
    refine ⟨⟨va,vb⟩,x,Application.join_coherent L R gL gR,?_,?_⟩
    · intro row member
      have h : Centers.Holds x row := by
        rcases List.mem_append.mp member with left | right
        · obtain ⟨source,hm,rfl⟩ := List.mem_map.mp left
          apply (Application.holds_renamed li x source).mpr
          rw [show (fun p i => x p (li i)) = L from readL]
          cases source <;> exact rowsL _ hm
        · obtain ⟨source,hm,rfl⟩ := List.mem_map.mp right
          apply (Application.holds_renamed ri x source).mpr
          rw [show (fun p i => x p (ri i)) = R from readR]
          cases source <;> exact rowsR _ hm
      cases row <;> exact h
    · change Ty.union ((Application.rename li l.body).subst x)
        ((Application.rename ri r.body).subst x) = .union a b
      rw [Application.subst_rename li x l.body,Application.subst_rename ri x r.body]
      rw [show (fun p i => x p (li i)) = L from readL,show (fun p i => x p (ri i)) = R from readR,eqL,eqR]

/-- Candidate collection is sound for arm bodies in one fixed scrutinee
context. It does not replace exhaustiveness or bind the scrutinee. -/
theorem packet_arms_sound {enums : List EnumDecl} {ctx : List Binding} {input : MonoTy}
    {lhs rhs : List (Pattern × Expr)} (l r : Scheme)
    (soundL : ∀ a, l.Instance a → ArmsTyping enums ctx input lhs a)
    (soundR : ∀ b, r.Instance b → ArmsTyping enums ctx input rhs b)
    (out : MonoTy) (inst : (packet l r).Instance out) :
    ArmsTyping enums ctx input (lhs ++ rhs) out := by
  obtain ⟨a,b,hl,hr,rfl⟩ := (packet_instance_iff l r out).mp inst
  exact collect_arms hl.1 hr.1 (soundL a hl) (soundR b hr)

/-- The two syntactic ways to expose an invariant slot do not make its
observations ambiguous. Under validity and coherence, its written
endpoints and any exposed centre all give the same observations. -/
theorem exposed_center_observations
    (lo pos : MonoTy) (hi neg : Demand)
    (valid : ∀ t, Guarantees t lo hi)
    (coherent : ∀ t, Guarantees t neg pos)
    (reveal : (lo = pos ∧ hi = neg) ∨
      ∃ lower upper, lo = .union lower pos ∧ hi = .inter upper neg) :
    ∀ table depth probe,
      (Probe.holdsAt table depth lo probe ↔ Probe.holdsAt table depth pos probe) ∧
      (Probe.holdsAt table depth hi probe ↔ Probe.holdsAt table depth neg probe) ∧
      (Probe.holdsAt table depth pos probe ↔ Probe.holdsAt table depth neg probe) := by
  intro t n q
  have edges :
      (Probe.holdsAt t n lo q → Probe.holdsAt t n pos q) ∧
      (Probe.holdsAt t n neg q → Probe.holdsAt t n hi q) := by
    rcases reveal with ⟨rfl,rfl⟩ | ⟨lower,upper,rfl,rfl⟩
    · exact ⟨id,id⟩
    · exact ⟨fun h => (Centers.union_observes.mp h).2,
        fun h => Centers.inter_observes.mpr (.inr h)⟩
  have toPos := edges.1
  have toHi := edges.2
  exact ⟨⟨toPos,fun h => valid t n q (toHi (coherent t n q h))⟩,
    ⟨fun h => coherent t n q (toPos (valid t n q h)),toHi⟩,
    ⟨coherent t n q,fun h => toPos (valid t n q (toHi h))⟩⟩

/-- A genuinely wider closed interval cannot be opened by choosing any
compatible point. A valid input may carry no explicit coherent centre. -/
theorem strict_slot_has_no_center
    (lo pos : MonoTy) (hi neg : Demand)
    (valid : ∀ t, Guarantees t lo hi)
    (coherent : ∀ t, Guarantees t neg pos)
    (gap : ∃ table depth probe, Probe.holdsAt table depth lo probe ∧
      ¬ Probe.holdsAt table depth hi probe) :
    ¬ ((lo = pos ∧ hi = neg) ∨
      ∃ lower upper, lo = .union lower pos ∧ hi = .inter upper neg) := by
  intro reveal
  obtain ⟨t,n,q,loSeen,notHi⟩ := gap
  obtain ⟨lp,hn,pn⟩ := exposed_center_observations lo pos hi neg valid coherent reveal t n q
  exact notHi (hn.mpr (pn.mp (lp.mp loSeen)))


end DeferredCase

namespace Casts

private abbrev Fit := CastTable → {p : Polarity} → MonoTy → Ty Empty p → Prop

private def fields (c : CastTable) (fit : Fit) {p : Polarity} (f : RecordTy Empty p)
    (label : Nat) (q : Probe) : Prop := Probe.step c fit (.record f) (.field label q)

private theorem fields_cons (c : CastTable) (fit : Fit) {p : Polarity}
    (a : Ty Empty p) (tail : RecordTy Empty p) (k j : Nat) (q : Probe) :
    fields c fit (.cons k a tail) j q =
      (if k = j then Probe.step c fit a q else fields c fit tail j q) := rfl

private def slot (c : CastTable) (fit : Fit) {p : Polarity} (a : TyArgs Empty p)
    (k : Nat) (q : SlotTest Probe) : Prop := Probe.step c fit (.tycon 0 a) (.slot 0 k q)

private theorem slot_head (c : CastTable) (fit : Fit) {p : Polarity} (a : TyArgs Empty p)
    (f g k : Nat) (q : SlotTest Probe) :
    Probe.step c fit (.tycon f a) (.slot g k q) ↔ f = g ∧ slot c fit a k q := by
  cases a <;> simp [slot,Probe.step]

private theorem slot_succ (c : CastTable) (fit : Fit) {p : Polarity} (a : TyArgs Empty p)
    (k : Nat) (q : SlotTest Probe) :
    (∀ t : Ty Empty p, slot c fit (.cov t a) (k+1) q ↔ slot c fit a k q) ∧
    (∀ t : Ty Empty p.flip, slot c fit (.contra t a) (k+1) q ↔ slot c fit a k q) ∧
    (∀ l : MonoTy, ∀ u : Demand, slot c fit (.inv l u a) (k+1) q ↔ slot c fit a k q) ∧
    (slot c fit (.unused a) (k+1) q ↔ slot c fit a k q) := by
  cases a <;> simp [slot,Probe.step]

private theorem step_mono (source target : CastTable) (fit : Fit)
    (included : ∀ a b, source a b → target a b)
    (args : ∀ {p} (v : MonoTy) (d : Ty Empty p), fit source v d → fit target v d)
    {p : Polarity} (ty : Ty Empty p) :
    ∀ q, Probe.step source fit ty q → Probe.step target fit ty q := by
  induction ty using Ty.rec
    (motive_2 := fun _ a => ∀ k q, slot source fit a k q → slot target fit a k q)
    (motive_3 := fun _ f => ∀ k q, fields source fit f k q → fields target fit f k q)
  case param name => exact nomatch name
  case int =>
    intro q h
    cases q <;> first | exact h | exact Or.imp id (included _ _) h
  case bool =>
    intro q h
    cases q <;> first | exact h | exact Or.imp id (included _ _) h
  case unit =>
    intro q h
    cases q <;> first | exact h | exact Or.imp id (included _ _) h
  case never => intro q h; cases q <;> exact h
  case any => intro q h; cases q <;> exact h
  case arrow domain out _ ih =>
    intro q h
    cases q <;> try exact h
    exact ⟨args _ _ h.1,ih _ h.2⟩
  case union left right ihL ihR =>
    intro q h
    cases q <;> first | exact h | exact ⟨ihL _ h.1,ihR _ h.2⟩
  case inter left right ihL ihR =>
    intro q h
    cases q <;> first | exact h | exact Or.imp (ihL _) (ihR _) h
  case record f ih =>
    intro q h
    cases q <;> try exact h
    exact ih _ _ h
  case tycon family a ih =>
    intro q h
    cases q with
    | slot g k test =>
      obtain ⟨head,seen⟩ := (slot_head source fit a family g k test).mp h
      exact (slot_head target fit a family g k test).mpr ⟨head,ih k test seen⟩
    | _ => cases a <;> first | exact h | exact Or.imp id (included _ _) h
  case nil => assumption
  case cov =>
    rename_i _ a tail head ih k q h
    cases k with
    | zero =>
      cases q <;> try exact h
      exact ⟨h.1,head _ h.2⟩
    | succ j =>
      exact ((slot_succ target fit tail j q).1 a).mpr
        (ih j q (((slot_succ source fit tail j q).1 a).mp h))
  case contra =>
    rename_i _ a tail _ ih k q h
    cases k with
    | zero =>
      cases q <;> try exact h
      exact ⟨h.1,args _ _ h.2⟩
    | succ j =>
      exact ((slot_succ target fit tail j q).2.1 a).mpr
        (ih j q (((slot_succ source fit tail j q).2.1 a).mp h))
  case inv =>
    rename_i _ l u tail _ _ ih k q h
    cases k with
    | zero => cases q <;> exact h
    | succ j =>
      exact ((slot_succ target fit tail j q).2.2.1 l u).mpr
        (ih j q (((slot_succ source fit tail j q).2.2.1 l u).mp h))
  case unused =>
    rename_i _ tail ih k q h
    cases k with
    | zero => cases q <;> exact h
    | succ j =>
      exact (slot_succ target fit tail j q).2.2.2.mpr
        (ih j q ((slot_succ source fit tail j q).2.2.2.mp h))
  case nil => assumption
  case cons =>
    rename_i _ k field tail head ih j q h
    rw [fields_cons] at h ⊢
    by_cases same : k = j
    · rw [ite_eq_left same] at h ⊢
      exact head q h
    · rw [ite_eq_right same] at h ⊢
      exact ih _ _ h

/-- Adding ambient casts can only add observations. Lower-endpoint
negations never invalidate this: their carried table is unchanged.
Argument tests decrease the depth and use the same fixed empty table
for the requirement. -/
theorem observes_mono (source target : CastTable)
    (included : ∀ a b, source a b → target a b) (depth : Nat)
    {p : Polarity} (ty : Ty Empty p) (q : Probe) :
    Probe.holdsAt source depth ty q → Probe.holdsAt target depth ty q := by
  induction depth generalizing p ty q with
  | zero =>
    exact step_mono source target (fun _ {_} _ _ => True) included (fun _ _ h => h) ty q
  | succ n ih =>
    let fit : Fit := fun c {_} v d =>
      ∀ probe, Probe.holdsAt CastTable.empty n d probe → Probe.holdsAt c n v probe
    exact step_mono source target fit included
      (fun _ _ check test ready => ih _ test (check test ready)) ty q

theorem accepts_mono (source target : CastTable)
    (included : ∀ a b, source a b → target a b)
    (value : MonoTy) (demand : Demand) :
    Accepts source value demand → Accepts target value demand := by
  rintro ⟨valid,well,read⟩
  exact ⟨valid,well,fun n q h => observes_mono source target included n value q (read n q h)⟩

end Casts

namespace Applied

theorem contra_all_tables_iff (a : Demand) (b : MonoTy)
    (as : TyArgs Empty .producer) (bs : TyArgs Empty .demand) :
    (∀ table, SlotTests table (.contra a as) (.contra b bs)) ↔
      Guarantees CastTable.empty b a ∧ ∀ table, SlotTests table as bs := by
  constructor
  · intro all
    exact ⟨((contra_empty_iff a b as bs).mp (all CastTable.empty)).1,
      fun t => ((contra_iff t a b as bs).mp (all t)).2⟩
  · rintro ⟨arg,tail⟩ table
    refine (contra_iff table a b as bs).mpr ⟨?_,tail table⟩
    intro n v check q ask
    exact Casts.observes_mono CastTable.empty table (fun _ _ no => False.elim no)
      n v q (check q (arg n q ask))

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
#print axioms Applied.contra_empty_iff
#print axioms Applied.contra_all_tables_iff
#print axioms Casts.observes_mono
#print axioms Casts.accepts_mono
#print axioms Applied.unused_iff
#print axioms Centers.normalizeRows
#print axioms Centers.within_merge_iff
#print axioms Centers.normalize_scheme_instance_iff
#print axioms Centers.normalize_names_unique
#print axioms Application.emit
#print axioms Application.emit_instance_iff
#print axioms Application.emitted_sound
#print axioms DeferredCase.collect_arms
#print axioms DeferredCase.accepts_union
#print axioms DeferredCase.subtype_union_iff
#print axioms DeferredCase.packet
#print axioms DeferredCase.packet_instance_iff
#print axioms DeferredCase.packet_arms_sound
#print axioms DeferredCase.exposed_center_observations
#print axioms DeferredCase.strict_slot_has_no_center

end Yulang.Goal.Impl
