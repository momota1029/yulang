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
def inferAtom (env : Env) (e : Expr) : Except InferError Scheme :=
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

theorem inferAtom_sound : Sound inferAtom := by
  intro env e scheme got
  cases e <;> try (simp [inferAtom] at got)
  case var i =>
    cases h : env.locals[i]? with
    | none => simp [h] at got
    | some s =>
      have eq : signatureScheme s = scheme := by simpa [inferAtom,h] using got
      subst scheme
      exact ⟨signature_inhabited s,fun t inst => .var (lookup_signature h) (.signature inst)⟩
  case lit value =>
    have eq : literalScheme value = scheme := by simpa [inferAtom] using got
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
          simpa [inferAtom,hh,ht] using got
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
    ∃ scheme u, inferAtom env e = .ok scheme ∧ scheme.Instance u ∧ Subtype u target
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
          exact ⟨signatureScheme s,t,by simp [inferAtom,h],inst,subRefl _ inst.1⟩
    · exact True.intro
  case lit _ value =>
    intro _ _
    cases value <;> exact ⟨_,_,rfl,literal_instance _,subRefl _ (literal_valid _)⟩
  case ctor _ family tag decl args t found tagExists inst =>
    intro _ _
    exact ⟨signatureScheme (decl.signature family args),t,
      by simp [inferAtom,found,tagExists],inst,subRefl _ inst.1⟩
  case subsume _ e _ _ _ step ih =>
    intro ctx ran
    obtain ⟨s,u,ret,inst,low⟩ := ih ctx ran
    exact ⟨s,u,ret,inst,subTrans low step⟩
  all_goals intro _; apply noAtomCoverage; simp [Atomic]
  all_goals
    first
    | intro _ h; contradiction
    | intro _; split <;> trivial

theorem inferAtom_principal (env : Env) (expr : Expr) (target : MonoTy)
    (atom : Atomic expr) (typed : Typing env expr target) :
    ∃ scheme instanceType, inferAtom env expr = .ok scheme ∧
      scheme.Instance instanceType ∧ Subtype instanceType target :=
  atomCoverage typed rfl atom

theorem inferAtom_complete (env : Env) (expr : Expr) (target : MonoTy)
    (atom : Atomic expr) (typed : Typing env expr target) :
    ∃ scheme, inferAtom env expr = .ok scheme := by
  obtain ⟨s,_,ret,_,_⟩ := inferAtom_principal env expr target atom typed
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
#print axioms inferAtom
#print axioms inferAtom_sound
#print axioms inferAtom_principal
#print axioms inferAtom_complete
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

namespace Ground

/-- First-written field lookup. Later duplicates are not read by a
probe, though their stored types will still be checked for validity. -/
def fieldAt {p : Polarity} : RecordTy Empty p → Nat → Option (Ty Empty p)
  | .nil, _ => none
  | .cons k a tail, j => if k = j then some a else fieldAt tail j

private def labels {p : Polarity} : RecordTy Empty p → List Nat
  | .nil => []
  | .cons k _ tail => k :: labels tail

mutual
  def nodes {α : Type} {p : Polarity} : Ty α p → Nat
    | .arrow a b => 1 + nodes a + nodes b
    | .union a b => 1 + nodes a + nodes b
    | .inter a b => 1 + nodes a + nodes b
    | .record fs => 1 + fieldsSize fs
    | .tycon _ as => 1 + argsSize as
    | _ => 1

  def argsSize {α : Type} {p : Polarity} : TyArgs α p → Nat
    | .nil => 1
    | .cov a rest => 1 + nodes a + argsSize rest
    | .contra a rest => 1 + nodes a + argsSize rest
    | .inv lo hi rest => 1 + nodes lo + nodes hi + argsSize rest
    | .unused rest => 1 + argsSize rest

  def fieldsSize {α : Type} {p : Polarity} : RecordTy α p → Nat
    | .nil => 1
    | .cons _ a rest => 1 + nodes a + fieldsSize rest
end

private theorem found_info {p : Polarity} (fields : RecordTy Empty p) (key : Nat)
    (t : Ty Empty p) (found : fieldAt fields key = some t) :
    key ∈ labels fields ∧ nodes t < fieldsSize fields := by
  revert key t
  apply RecordTy.rec
    (motive_1 := fun _ _ => True) (motive_2 := fun _ _ => True)
    (motive_3 := fun _ fs => ∀ j u, fieldAt fs j = some u →
      j ∈ labels fs ∧ nodes u < fieldsSize fs) (t := fields)
  all_goals try (intros; exact True.intro)
  case nil => intro _ j u hit; simp [fieldAt] at hit
  case cons =>
    intro mode k a tail _ ih j u hit
    by_cases same : k = j
    · subst j
      have eq : a = u := by simpa [fieldAt] using hit
      subst u
      refine ⟨List.mem_cons_self,?_⟩
      simp [fieldsSize]
      omega
    · have prev := ih j u (by simpa [fieldAt,same] using hit)
      refine ⟨List.mem_cons_of_mem _ prev.1,?_⟩
      have small := prev.2
      simp [fieldsSize]
      omega

private theorem readField {p : Polarity} (fields : RecordTy Empty p) (key : Nat)
    (table : CastTable) (depth : Nat) (q : Probe) :
    Probe.holdsAt table depth (.record fields) (.field key q) ↔
      ∃ t, fieldAt fields key = some t ∧ Probe.holdsAt table depth t q := by
  induction fields using RecordTy.rec (motive_1 := fun _ _ => True) (motive_2 := fun _ _ => True)
  all_goals try (intros; exact True.intro)
  case nil =>
    constructor
    · intro no; cases depth <;> exact False.elim no
    · rintro ⟨_,impossible,_⟩
      cases impossible
  case cons mode k a tail _ ih =>
    rw [fieldAtCons]
    by_cases same : k = key
    · simp [same,fieldAt]
    · simpa [same,fieldAt] using ih

/- The natural counter is only an input-size recursion witness. The
public check below uses a bound proved adequate for every finite input. -/
mutual
  def eval : Nat → MonoTy → Demand → Bool
    | 0, _, _ => false
    | fuel+1, p, d =>
      match p,d with
      | .never, _ => true
      | .union a b, _ => eval fuel a d && eval fuel b d
      | _, .any => true
      | _, .inter a b => eval fuel p a && eval fuel p b
      | .int,.int | .bool,.bool | .unit,.unit => true
      | .arrow a b,.arrow c e => eval fuel c a && eval fuel b e
      | .tycon f as,.tycon g bs => (f == g) && evalArgs fuel as bs
      | .record left,.record right =>
        (labels right).all fun j =>
          match fieldAt right j with
          | none => true
          | some need =>
            match fieldAt left j with
            | none => false
            | some got => eval fuel got need
      | _,_ => false
  termination_by structural fuel _ _ => fuel

  def evalArgs : Nat → TyArgs Empty .producer → TyArgs Empty .demand → Bool
    | 0,_,_ => false
    | fuel+1, a, b =>
      match a,b with
      | .nil,.nil => true
      | .cov x xs,.cov y ys => eval fuel x y && evalArgs fuel xs ys
      | .contra x xs,.contra y ys => eval fuel y x && evalArgs fuel xs ys
      | .inv l u xs,.inv l' u' ys =>
        eval fuel l u' && (eval fuel l' u && evalArgs fuel xs ys)
      | .unused xs,.unused ys => evalArgs fuel xs ys
      | _,_ => false
  termination_by structural fuel _ _ => fuel
end

private abbrev AtEmpty (a : MonoTy) (b : Demand) := Guarantees CastTable.empty a b
private abbrev AllTables (a : MonoTy) (b : Demand) := ∀ table, Guarantees table a b

private abbrev Slots (table : CastTable)
    (a : TyArgs Empty .producer) (b : TyArgs Empty .demand) : Prop :=
  ∀ n j q, slotHolds table n b j q → slotHolds table n a j q

private abbrev ClosedTypeResult (fuel : Nat) (a : MonoTy) (b : Demand) : Prop :=
  (eval fuel a b = true ↔ AtEmpty a b) ∧ (eval fuel a b = true → AllTables a b)

private abbrev ClosedArgsResult (fuel : Nat)
    (a : TyArgs Empty .producer) (b : TyArgs Empty .demand) : Prop :=
  (evalArgs fuel a b = true ↔ a.modes = b.modes ∧ Slots CastTable.empty a b) ∧
    (evalArgs fuel a b = true → ∀ table, Slots table a b)

private theorem trivial_probe {p : Polarity} (table : CastTable) (d : Nat) (a : Ty Empty p) :
    Probe.holdsAt table d a .trivial := by
  cases a <;> cases d <;> exact True.intro

private theorem type_union (table : CastTable) (a b : MonoTy) (d : Demand) :
    Guarantees table (.union a b) d ↔ Guarantees table a d ∧ Guarantees table b d := by
  constructor
  · intro h
    exact ⟨fun n q seen => (Centers.union_observes.mp (h n q seen)).1,
        fun n q seen => (Centers.union_observes.mp (h n q seen)).2⟩
  · rintro ⟨ha,hb⟩ n q seen
    exact Centers.union_observes.mpr ⟨ha n q seen,hb n q seen⟩

private theorem type_inter (table : CastTable) (a : MonoTy) (b d : Demand) :
    Guarantees table a (.inter b d) ↔ Guarantees table a b ∧ Guarantees table a d := by
  constructor
  · intro h
    exact ⟨fun n q seen => h n q (Centers.inter_observes.mpr (.inl seen)),
        fun n q seen => h n q (Centers.inter_observes.mpr (.inr seen))⟩
  · rintro ⟨hb,hd⟩ n q seen
    rcases Centers.inter_observes.mp seen with l | r
    · exact hb n q l
    · exact hd n q r

private theorem type_any (table : CastTable) (p : MonoTy) :
    Guarantees table p (Ty.any : Demand) := by
  intro n q seen
  cases q <;> first | exact trivial_probe _ _ _ | cases n <;> exact False.elim seen

private theorem type_never (table : CastTable) (d : Demand) :
    Guarantees table (Ty.never : MonoTy) d := by
  intro n q _
  cases n <;> cases q <;> exact True.intro

private theorem arrow_forward (a : Demand) (b : MonoTy) (c : MonoTy) (d : Demand)
    (h : AtEmpty (.arrow a b) (.arrow c d)) : AtEmpty c a ∧ AtEmpty b d := by
  constructor
  · intro n q seen
    have got := h (n+1) (.call c .trivial)
      ⟨fun _ pass => pass,trivial_probe CastTable.empty (n+1) d⟩
    exact got.1 q seen
  · intro n q seen
    cases n with
    | zero => exact (h 0 (.call c q) ⟨trivial,seen⟩).2
    | succ k => exact (h (k+1) (.call c q) ⟨fun _ pass => pass,seen⟩).2

private theorem arrow_backward (a : Demand) (b : MonoTy) (c : MonoTy) (d : Demand)
    (input : AtEmpty c a) (output : AllTables b d) :
    AllTables (.arrow a b) (.arrow c d) := by
  intro t n q seen
  cases q <;> try (cases n <;> exact seen)
  case call v probe =>
    have moved := output t n probe
    cases n with
    | zero => exact ⟨trivial,moved seen.2⟩
    | succ k =>
      exact ⟨fun req need => seen.1 req (input k req need),moved seen.2⟩

private def FieldFits (r : CastTable) (a : RecordTy Empty .producer) (b : RecordTy Empty .demand) : Prop :=
  ∀ j spec, fieldAt b j = some spec →
    ∃ got, fieldAt a j = some got ∧ Guarantees r got spec

private theorem record_truth (table : CastTable)
    (a : RecordTy Empty .producer) (b : RecordTy Empty .demand) :
    Guarantees table (.record a) (.record b) ↔ FieldFits table a b := by
  constructor
  · intro all j required lookup
    have valid := (readField b j table 0 .trivial).mpr ⟨required,lookup,trivial_probe _ _ _⟩
    obtain ⟨found,live,_⟩ := (readField a j table 0 .trivial).mp (all 0 (.field j .trivial) valid)
    refine ⟨found,live,fun n q h => ?_⟩
    have hq := (readField b j table n q).mpr ⟨required,lookup,h⟩
    obtain ⟨got,eq,seen⟩ := (readField a j table n q).mp (all n (.field j q) hq)
    rw [live] at eq
    cases eq
    exact seen
  · intro h n q used
    cases q <;> try (cases n <;> exact used)
    case field j probe =>
      obtain ⟨need,hit,held⟩ := (readField b j table n probe).mp used
      obtain ⟨got,read,moves⟩ := h j need hit
      exact (readField a j table n probe).mpr ⟨got,read,moves n probe held⟩

private theorem record_eval (fuel : Nat) (a : RecordTy Empty .producer)
    (b : RecordTy Empty .demand)
    (ih : ∀ p d, nodes p + nodes d < fuel → ClosedTypeResult fuel p d)
    (size : fieldsSize a + fieldsSize b < fuel) :
    let truth := (labels b).all fun j => match fieldAt b j with
      | none => true
      | some want => match fieldAt a j with | none => false | some got => eval fuel got want
    (truth = true ↔ FieldFits CastTable.empty a b) ∧
      (truth = true → ∀ table, FieldFits table a b) := by
  dsimp only
  rw [List.all_eq_true]
  have bound := fun c t j (q : fieldAt a j = some c) (q' : fieldAt b j = some t) => by
    have p := (found_info a j c q).2
    have d := (found_info b j t q').2
    show nodes c + nodes t < fuel
    omega
  refine ⟨⟨?_,?_⟩,?_⟩
  · intro h j want need
    have actual := h j (found_info b j want need).1
    cases seen : fieldAt a j with
    | none => simp [need,seen] at actual
    | some got =>
      exact ⟨got,rfl,(ih got want (bound got want j seen need)).1.mp (by simpa [need,seen] using actual)⟩
  · intro sem j _
    cases need : fieldAt b j with
    | none => simp
    | some want =>
      obtain ⟨got,seen,works⟩ := sem j want need
      simp [seen,(ih got want (bound got want j seen need)).1.mpr works]
  · intro h table j want need
    have actual := h j (found_info b j want need).1
    cases seen : fieldAt a j with
    | none => simp [need,seen] at actual
    | some got =>
      exact ⟨got,rfl,(ih got want (bound got want j seen need)).2 (by simpa [need,seen] using actual) table⟩

private theorem cov_slots (a : MonoTy) (b : Demand)
    (as : TyArgs Empty .producer) (bs : TyArgs Empty .demand)
    (h : AllTables a b) (tail : ∀ table, Slots table as bs) :
    ∀ table, Slots table (.cov a as) (.cov b bs) := by
  intro table n j q seen
  cases j with
  | zero =>
    cases q with
    | output q =>
      exact (Applied.covZero table n a as q).mpr (h table n q ((Applied.covZero table n b bs q).mp seen))
    | _ => cases n <;> exact seen
  | succ j =>
    exact ((succSlot table n as j q).1 a).mpr
      (tail table n j q (((succSlot table n bs j q).1 b).mp seen))

private theorem contra_slots (a : Demand) (b : MonoTy)
    (as : TyArgs Empty .producer) (bs : TyArgs Empty .demand)
    (h : AtEmpty b a) (tail : ∀ table, Slots table as bs) :
    ∀ table, Slots table (.contra a as) (.contra b bs) := by
  intro table n j q seen
  cases j with
  | zero =>
    cases q with
    | input v =>
      cases n with
      | zero => exact seen
      | succ k =>
        apply (Applied.contraZero (p := .producer) table k a as v).mpr
        intro q read
        exact ((Applied.contraZero (p := .demand) table k b bs v).mp seen) q (h k q read)
    | _ => cases n <;> exact seen
  | succ j =>
    exact ((succSlot table n as j q).2.1 a).mpr
      (tail table n j q (((succSlot table n bs j q).2.1 b).mp seen))

private theorem inv_slots (a c : MonoTy) (b d : Demand)
    (as : TyArgs Empty .producer) (bs : TyArgs Empty .demand)
    (f : AllTables a d) (g : AllTables c b) (tail : ∀ table, Slots table as bs) :
    ∀ table, Slots table (.inv a b as) (.inv c d bs) := by
  intro table n j q seen
  cases j with
  | zero =>
    cases q with
    | upper carried probe =>
      have out := f carried n probe
      cases n <;> exact ⟨rfl,out seen.2⟩
    | lower carried probe =>
      have back := g carried n probe
      cases n <;> exact ⟨rfl,fun supplied => seen.2 (back supplied)⟩
    | _ => cases n <;> exact seen
  | succ j =>
    exact ((succSlot table n as j q).2.2.1 a b).mpr
      (tail table n j q (((succSlot table n bs j q).2.2.1 c d).mp seen))

private theorem unused_slots (as : TyArgs Empty .producer) (bs : TyArgs Empty .demand)
    (tail : ∀ table, Slots table as bs) :
    ∀ table, Slots table (.unused as) (.unused bs) := by
  intro table n j q seen
  cases j with
  | zero => cases n <;> cases q <;> exact seen
  | succ j =>
    exact (succSlot table n as j q).2.2.2.mpr
      (tail table n j q ((succSlot table n bs j q).2.2.2.mp seen))

private theorem types_applied_forward (f g : Nat) (a : TyArgs Empty .producer)
    (b : TyArgs Empty .demand) (h : AtEmpty (.tycon f a) (.tycon g b)) :
    f = g ∧ a.modes = b.modes ∧ Slots CastTable.empty a b := by
  by_cases arity : b.modes = []
  · cases b <;> simp [TyArgs.modes] at arity
    have found := h 0 (.nominal g) (Or.inl rfl)
    cases a <;> simp [Probe.holdsAt,Probe.step,CastTable.empty] at found
    exact ⟨found,rfl,Applied.nil_holds _⟩
  · have need := (Applied.appliedHead CastTable.empty 0 g g b b.modes).mpr ⟨arity,rfl,rfl⟩
    have seen := (Applied.appliedHead CastTable.empty 0 f g a b.modes).mp (h 0 (.applied g b.modes) need)
    refine ⟨seen.2.1,seen.2.2,fun n j test req => ?_⟩
    have toGive := (slotFamily CastTable.empty n b g g j test).mpr ⟨rfl,req⟩
    exact ((slotFamily CastTable.empty n a f g j test).mp (h n (.slot g j test) toGive)).2

private theorem types_applied_backward (f : Nat) (a : TyArgs Empty .producer)
    (b : TyArgs Empty .demand) (modes : a.modes = b.modes)
    (slots : ∀ table, Slots table a b) :
    AllTables (.tycon f a) (.tycon f b) := by
  intro table n q used
  by_cases arity : b.modes = []
  · cases b <;> simp [TyArgs.modes] at arity
    cases a <;> simp [TyArgs.modes] at modes
    cases n <;> cases q <;> exact used
  · rcases Applied.otherProbes b arity f table n q used with rfl | ⟨g,ms,rfl⟩ | ⟨g,j,test,rfl⟩
    · exact trivial_probe _ _ _
    · have ask := (Applied.appliedHead table n f g b ms).mp used
      exact (Applied.appliedHead table n f g a ms).mpr
        ⟨modes.symm ▸ arity,ask.2.1,modes.trans ask.2.2⟩
    · have ask := (slotFamily table n b f g j test).mp used
      exact (slotFamily table n a f g j test).mpr ⟨ask.1,slots table n j test ask.2⟩

private theorem all_of_closed (fuel : Nat) (a : MonoTy) (b : Demand)
    (h : ClosedTypeResult fuel a b) :
    eval fuel a b = true ↔ AllTables a b :=
  ⟨h.2,fun all => h.1.mpr (all CastTable.empty)⟩

private theorem args_step (fuel : Nat)
    (types : ∀ a b, nodes a + nodes b < fuel → ClosedTypeResult fuel a b)
    (args : ∀ a b, argsSize a + argsSize b < fuel → ClosedArgsResult fuel a b)
    (a : TyArgs Empty .producer) (b : TyArgs Empty .demand)
    (enough : argsSize a + argsSize b < fuel+1) :
    ClosedArgsResult (fuel+1) a b := by
  cases a <;> cases b
  case nil.nil =>
    refine ⟨⟨fun _ => ⟨rfl,Applied.nil_holds _⟩,fun _ => by simp [evalArgs]⟩,?_⟩
    intro _ table n j test seen
    cases n <;> exact seen
  case cov.cov a as b bs =>
    have room := enough
    simp [argsSize] at room
    have c := types a b (by omega)
    have r := args as bs (by omega)
    refine ⟨?_,?_⟩
    · simp only [evalArgs,Bool.and_eq_true,c.1,r.1,TyArgs.modes,List.cons.injEq,true_and]
      rw [show (Slots CastTable.empty (.cov a as) (.cov b bs)) ↔
        AtEmpty a b ∧ Slots CastTable.empty as bs from Applied.cov_iff _ _ _ _ _]
      exact and_left_comm
    · intro ok
      have both : eval fuel a b = true ∧ evalArgs fuel as bs = true :=
        by simpa only [evalArgs,Bool.and_eq_true] using ok
      exact cov_slots _ _ _ _ (c.2 both.1) (r.2 both.2)
  case contra.contra a as b bs =>
    have room := enough
    change (1 + @nodes Empty .demand a + argsSize as) + (1 + @nodes Empty .producer b + argsSize bs) < fuel+1 at room
    have c := types b a (by omega)
    have r := args as bs (by omega)
    refine ⟨?_,?_⟩
    · simp only [evalArgs,Bool.and_eq_true,c.1,r.1,TyArgs.modes,List.cons.injEq,true_and]
      rw [show (Slots CastTable.empty (.contra a as) (.contra b bs)) ↔
        AtEmpty b a ∧ Slots CastTable.empty as bs from Applied.contra_empty_iff _ _ _ _]
      exact and_left_comm
    · intro ok
      have both : eval fuel b a = true ∧ evalArgs fuel as bs = true :=
        by simpa only [evalArgs,Bool.and_eq_true] using ok
      exact contra_slots _ _ _ _ (c.1.mp both.1) (r.2 both.2)
  case inv.inv a b as c d bs =>
    have room := enough
    simp [argsSize] at room
    have left := all_of_closed fuel a d (types a d (by omega))
    have right := all_of_closed fuel c b (types c b (by omega))
    have rest := args as bs (by omega)
    refine ⟨?_,?_⟩
    · simp only [evalArgs,Bool.and_eq_true,left,right,rest.1,TyArgs.modes,List.cons.injEq,true_and]
      rw [show (Slots CastTable.empty (.inv a b as) (.inv c d bs)) ↔
        AllTables a d ∧ AllTables c b ∧ Slots CastTable.empty as bs from Applied.inv_iff _ _ _ _ _ _ _]
      simp only [and_left_comm]
    · intro ok
      have both : eval fuel a d = true ∧ eval fuel c b = true ∧ evalArgs fuel as bs = true :=
        by simpa only [evalArgs,Bool.and_eq_true] using ok
      exact inv_slots _ _ _ _ _ _ (left.mp both.1) (right.mp both.2.1) (rest.2 both.2.2)
  case unused.unused a b =>
    have room := enough
    simp [argsSize] at room
    have rest := args a b (by omega)
    refine ⟨?_,?_⟩
    · simp only [evalArgs,rest.1,TyArgs.modes,List.cons.injEq,true_and]
      rw [show Slots CastTable.empty (.unused a) (.unused b) ↔ Slots CastTable.empty a b
        from Applied.unused_iff _ _ _]
    · intro ok
      exact unused_slots _ _ (rest.2 (by simpa only [evalArgs] using ok))
  all_goals simp [ClosedArgsResult,evalArgs,TyArgs.modes]

private theorem reject_at_zero (a : MonoTy) (b : Demand) (q : Probe)
    (needed : Probe.holdsAt CastTable.empty 0 b q)
    (absent : ¬ Probe.holdsAt CastTable.empty 0 a q) : ¬ AtEmpty a b :=
  fun h => absent (h 0 q needed)

private def headProbe (f : Nat) (b : TyArgs Empty .demand) : Probe :=
  if b.modes = [] then .nominal f else .applied f b.modes

private theorem hasHead (f : Nat) (b : TyArgs Empty .demand) :
    Probe.holdsAt CastTable.empty 0 (.tycon f b) (headProbe f b) := by
  cases b <;> simp [headProbe,TyArgs.modes,Probe.holdsAt,Probe.step]

private theorem yes_result (n : Nat) (a : MonoTy) (b : Demand)
    (ok : eval n a b = true) (all : AllTables a b) :
    ClosedTypeResult n a b := by
  exact ⟨⟨fun _ => all _,fun _ => ok⟩,fun _ => all⟩

private theorem false_result (n : Nat) (a : MonoTy) (b : Demand)
    (no : eval n a b = false) (bad : ¬ AtEmpty a b) :
    ClosedTypeResult n a b := by
  simp [ClosedTypeResult,no,bad]

private theorem union_step (n : Nat) (l r : MonoTy) (d : Demand)
    (left : ClosedTypeResult n l d) (right : ClosedTypeResult n r d) :
    ClosedTypeResult (n+1) (.union l r) d := by
  refine ⟨?_,?_⟩
  · simp only [eval,Bool.and_eq_true,left.1,right.1,type_union]
  · intro yes table
    have both : eval n l d = true ∧ eval n r d = true :=
      by simpa only [eval,Bool.and_eq_true] using yes
    exact (type_union table l r d).mpr ⟨left.2 both.1 table,right.2 both.2 table⟩

private theorem inter_step (n : Nat) (a : MonoTy) (l r : Demand)
    (shape : eval (n+1) a (.inter l r) = (eval n a l && eval n a r))
    (left : ClosedTypeResult n a l) (right : ClosedTypeResult n a r) :
    ClosedTypeResult (n+1) a (.inter l r) := by
  refine ⟨?_,?_⟩
  · simp only [shape,Bool.and_eq_true,left.1,right.1,type_inter]
  · intro yes table
    have both : eval n a l = true ∧ eval n a r = true := by
      simpa only [shape,Bool.and_eq_true] using yes
    exact (type_inter table a l r).mpr ⟨left.2 both.1 table,right.2 both.2 table⟩

/- The same witness tactics below handle many differently shaped roots. -/
set_option linter.unusedSimpArgs false in
private theorem types_step (fuel : Nat)
    (types : ∀ a b, nodes a + nodes b < fuel → ClosedTypeResult fuel a b)
    (args : ∀ a b, argsSize a + argsSize b < fuel → ClosedArgsResult fuel a b)
    (a : MonoTy) (b : Demand) (enough : nodes a + nodes b < fuel+1) :
    ClosedTypeResult (fuel+1) a b := by
  cases a
  case param name => exact nomatch name
  case never =>
    exact yes_result _ _ _ (by simp [eval]) (fun c => type_never c b)
  case union l r =>
    have small := enough
    simp [nodes] at small
    exact union_step fuel l r b (types l b (by omega)) (types r b (by omega))
  all_goals cases b
  all_goals try (rename_i impossible; exact Empty.elim impossible)
  all_goals try
    (apply yes_result _ _ (.any : Demand)
     · simp [eval]
     · exact fun c => type_any c _
     done)
  all_goals try
    (apply inter_step
     · simp [eval]
     · apply types; simp [nodes] at enough ⊢; omega
     · apply types; simp [nodes] at enough ⊢; omega
     done)
  case arrow.arrow a b c d =>
    have room := enough
    change (1 + @nodes Empty .demand a + @nodes Empty .producer b) + (1 + @nodes Empty .producer c + @nodes Empty .demand d) < fuel+1 at room
    have input := types c a (by omega)
    have output := types b d (by omega)
    have all : eval (fuel+1) (.arrow a b) (.arrow c d) = true →
        AllTables (.arrow a b) (.arrow c d) := by
      intro ok
      have two : eval fuel c a = true ∧ eval fuel b d = true :=
        by simpa only [eval,Bool.and_eq_true] using ok
      exact arrow_backward a b c d (input.1.mp two.1) (output.2 two.2)
    refine ⟨⟨fun yes => all yes CastTable.empty,?_⟩,all⟩
    intro h
    obtain ⟨i,o⟩ := arrow_forward a b c d h
    simp [eval,input.1.mpr i,output.1.mpr o]
  case record.record a b =>
    have room := enough
    simp [nodes] at room
    have tested := record_eval fuel a b types (by omega)
    refine ⟨?_,?_⟩
    · simpa only [eval] using tested.1.trans (record_truth CastTable.empty a b).symm
    · intro ok table
      exact (record_truth _ a b).mpr (tested.2 (by simpa only [eval] using ok) table)
  case tycon.tycon f a g b =>
    have room := enough
    simp [nodes] at room
    have tested := args a b (by omega)
    have all : eval (fuel+1) (.tycon f a) (.tycon g b) = true →
        AllTables (.tycon f a) (.tycon g b) := by
      intro yes
      have both : f = g ∧ evalArgs fuel a b = true :=
        by simpa only [eval,Bool.and_eq_true,beq_iff_eq] using yes
      obtain ⟨rfl,as⟩ := both
      exact types_applied_backward _ a b (tested.1.mp as).1 (tested.2 as)
    refine ⟨⟨fun yes => all yes CastTable.empty,?_⟩,all⟩
    intro checked
    obtain ⟨rfl,modes,slots⟩ := types_applied_forward f g a b checked
    simp [eval,tested.1.mpr ⟨modes,slots⟩]
  all_goals try
    (apply yes_result
     · simp [eval]
     · intro table n q h; cases n <;> cases q <;> exact h
     done)
  all_goals
    apply false_result
    · simp [eval]
    · first
      | (apply reject_at_zero _ _ .int
         · simp [Probe.holdsAt,Probe.step,CastTable.empty]
         · first | (simp [Probe.holdsAt,Probe.step,CastTable.empty]; done) |
            (cases ‹TyArgs Empty .producer› <;> simp [Probe.holdsAt,Probe.step,CastTable.empty])
         done)
      | (apply reject_at_zero _ _ .bool
         · simp [Probe.holdsAt,Probe.step,CastTable.empty]
         · first | (simp [Probe.holdsAt,Probe.step,CastTable.empty]; done) |
            (cases ‹TyArgs Empty .producer› <;> simp [Probe.holdsAt,Probe.step,CastTable.empty])
         done)
      | (apply reject_at_zero _ _ .unit
         · simp [Probe.holdsAt,Probe.step,CastTable.empty]
         · first | (simp [Probe.holdsAt,Probe.step,CastTable.empty]; done) |
            (cases ‹TyArgs Empty .producer› <;> simp [Probe.holdsAt,Probe.step,CastTable.empty])
         done)
      | (apply reject_at_zero _ _ .records
         · simp [Probe.holdsAt,Probe.step,CastTable.empty]
         · first | (simp [Probe.holdsAt,Probe.step,CastTable.empty]; done) |
            (cases ‹TyArgs Empty .producer› <;> simp [Probe.holdsAt,Probe.step,CastTable.empty])
         done)
      | (apply reject_at_zero _ _ (.call .never .trivial)
         · exact ⟨trivial,trivial_probe CastTable.empty 0 _⟩
         · first | (simp [Probe.holdsAt,Probe.step,CastTable.empty]; done) |
            (cases ‹TyArgs Empty .producer› <;> simp [Probe.holdsAt,Probe.step,CastTable.empty])
         done)
      | (rename_i f b
         apply reject_at_zero _ _ (headProbe f b)
         · exact hasHead f b
         · unfold headProbe
           split <;> simp [Probe.holdsAt,Probe.step,CastTable.empty]
         done)

private theorem by_fuel (fuel : Nat) :
    (∀ a b, nodes a + nodes b < fuel → ClosedTypeResult fuel a b) ∧
    (∀ a b, argsSize a + argsSize b < fuel → ClosedArgsResult fuel a b) := by
  induction fuel with
  | zero => exact ⟨fun _ _ h => by omega,fun _ _ h => by omega⟩
  | succ k ih => exact ⟨types_step k ih.1 ih.2,args_step k ih.1 ih.2⟩

/-- Executable closed comparison for every finite producer/demand
pair. There is no separate depth trial or unknown result. -/
def guarantees (a : MonoTy) (b : Demand) : Bool := eval (nodes a + nodes b + 1) a b

theorem guarantees_empty_iff (a : MonoTy) (b : Demand) :
    guarantees a b = true ↔ Guarantees CastTable.empty a b :=
  (by_fuel _).1 a b (by omega) |>.1

theorem guarantees_all_iff (a : MonoTy) (b : Demand) :
    guarantees a b = true ↔ ∀ table, Guarantees table a b :=
  all_of_closed _ a b ((by_fuel _).1 a b (by omega))

/-- The polarity restriction is essential. No corresponding assertion
is made here for producer-to-producer Guarantees or Subtype. -/
theorem closed_polar_all_iff (a : MonoTy) (b : Demand) :
    Guarantees CastTable.empty a b ↔ ∀ table, Guarantees table a b :=
  (guarantees_empty_iff a b).symm.trans (guarantees_all_iff a b)

mutual
  /-- Check every written interval, independently of its visibility to
  the consumer. Record shadowing cannot hide an invalid annotation. -/
  def validTy {p : Polarity} : Ty Empty p → Bool
    | .arrow a b => validTy a && validTy b
    | .union a b => validTy a && validTy b
    | .inter a b => validTy a && validTy b
    | .record fs => validFields fs
    | .tycon _ as => validArgs as
    | _ => true

  def validArgs {p : Polarity} : TyArgs Empty p → Bool
    | .nil => true
    | .cov a tail => validTy a && validArgs tail
    | .contra a tail => validTy a && validArgs tail
    | .inv lo hi tail =>
      validTy lo && (validTy hi && (guarantees lo hi && validArgs tail))
    | .unused tail => validArgs tail

  def validFields {p : Polarity} : RecordTy Empty p → Bool
    | .nil => true
    | .cons _ a tail => validTy a && validFields tail
end

theorem valid_iff {p : Polarity} (t : Ty Empty p) :
    validTy t = true ↔ t.Valid := by
  apply Ty.rec
    (motive_1 := fun _ ty => validTy ty = true ↔ ty.Valid)
    (motive_2 := fun _ as => validArgs as = true ↔ as.Valid)
    (motive_3 := fun _ fs => validFields fs = true ↔ fs.Valid)
    (t := t)
  all_goals intros <;> simp_all only [validTy,validArgs,validFields,Ty.Valid,TyArgs.Valid,
    RecordTy.Valid,Bool.and_eq_true,guarantees_all_iff]

/-- Decidable closed argument acceptance in the frozen empty-table
semantics, including validity of source and requirement. -/
def accepts (a : MonoTy) (b : Demand) : Bool :=
  validTy a && (validTy b && guarantees a b)

theorem accepts_iff (a : MonoTy) (b : Demand) :
    accepts a b = true ↔ Accepts CastTable.empty a b := by
  simp only [accepts,Bool.and_eq_true,valid_iff,guarantees_empty_iff]
  rfl

#print axioms guarantees
#print axioms guarantees_empty_iff
#print axioms guarantees_all_iff
#print axioms closed_polar_all_iff
#print axioms valid_iff
#print axioms accepts
#print axioms accepts_iff

/-- Unsupported producer-to-producer bounds must not be treated as
accepted. The checker verifies precisely demand and centre rows for a
supplied closed assignment; it does not choose such an assignment. -/
def supported {n : Nat} : Bound (Fin n) → Prop
  | .subtype _ _ => False
  | _ => True

def checkRow {n : Nat} (x : Assignment n) : Bound (Fin n) → Bool
  | .subtype _ _ => false
  | .accepts a d => accepts (a.subst x) (d.subst x)
  | .within j lo hi =>
    let l := lo.subst x
    let u := hi.subst x
    validTy l && (validTy u &&
      (guarantees l (x .demand j) &&
        (guarantees (x .producer j) (x .demand j) && guarantees (x .producer j) u)))

private theorem supported_check_iff {n : Nat} (x : Assignment n) (b : Bound (Fin n))
    (inScope : supported b) : checkRow x b = true ↔ Centers.Holds x b := by
  cases b
  case subtype => contradiction
  case accepts => exact accepts_iff _ _
  case within j lo hi =>
    rw [checkRow]
    simp only [Bool.and_eq_true,valid_iff,guarantees_all_iff,Centers.Holds,Assignment.Within]
    constructor
    · rintro ⟨l,u,first,match_,last⟩
      exact ⟨l,u,fun c => ⟨first c,match_ c,last c⟩⟩
    · rintro ⟨l,u,bounds⟩
      exact ⟨l,u,fun c => (bounds c).1,fun c => (bounds c).2.1,fun c => (bounds c).2.2⟩

private theorem check_supported {n : Nat} (x : Assignment n) (b : Bound (Fin n))
    (h : checkRow x b = true) : supported b := by
  cases b with
  | subtype => cases h
  | accepts | within => exact True.intro

/-- A certificate verifier, not an open-variable constraint solver. The
assignment is read once and shared by all rows and the output body. -/
def verifyWitness (s : Scheme) (x : Assignment s.parameters) : Bool :=
  validTy (s.body.subst x) && s.bounds.all (checkRow x)

theorem verified_instance (s : Scheme) (x : Assignment s.parameters)
    (coherent : Coherent x) (certificate : verifyWitness s x = true) :
    s.Instance (s.body.subst x) := by
  have parts : validTy (s.body.subst x) = true ∧ s.bounds.all (checkRow x) = true :=
    by simpa only [verifyWitness,Bool.and_eq_true] using certificate
  refine ⟨(valid_iff _).mp parts.1,x,coherent,?_,rfl⟩
  intro b member
  have yes := List.all_eq_true.mp parts.2 b member
  have h := (supported_check_iff x b (check_supported x b yes)).mp yes
  cases b <;> exact h

private def zeroAssignment {n : Nat} (zero : n = 0) : Assignment n :=
  fun _ i => Fin.elim0 (i.cast zero)

private theorem zeroCoherent {n : Nat} (hz : n = 0) : Coherent (zeroAssignment hz) :=
  fun i => Fin.elim0 (i.cast hz)

private theorem zeroUnique {n : Nat} (hz : n = 0) (x : Assignment n) :
    x = zeroAssignment hz := by
  funext p i
  exact Fin.elim0 (i.cast hz)

/-- A scheme with no quantified names has only one assignment. Thus
this phase is exact for the supported ground rows, with no model search. -/
def checkPacket (s : Scheme) : Bool :=
  if h : s.parameters = 0 then verifyWitness s (zeroAssignment h) else false

theorem packet_live (s : Scheme) (checked : checkPacket s = true) :
    ∃ t, s.Instance t := by
  unfold checkPacket at checked
  split at checked
  · rename_i zero
    exact ⟨_,verified_instance s (zeroAssignment zero) (zeroCoherent zero) checked⟩
  · contradiction

theorem check_packet_iff (s : Scheme) (zero : s.parameters = 0)
    (rows : ∀ r ∈ s.bounds, supported r) :
    checkPacket s = true ↔ ∃ t, s.Instance t := by
  refine ⟨packet_live s,?_⟩
  rintro ⟨t,valid,x,_,all,returned⟩
  have unique := zeroUnique zero x
  subst x
  have usable : (s.body.subst (zeroAssignment zero)).Valid := by rw [returned]; exact valid
  have each : s.bounds.all (checkRow (zeroAssignment zero)) = true := by
    apply List.all_eq_true.mpr
    intro row member
    apply (supported_check_iff _ row (rows row member)).mpr
    cases row <;> exact all _ member
  simp [checkPacket,zero,verifyWitness,(valid_iff _).mpr usable,each]

#print axioms verifyWitness
#print axioms verified_instance
#print axioms checkPacket
#print axioms check_packet_iff




/-- A concrete coherent assignment, not an enumeration of candidates.
Closed packets have no other assignment. For open packets it certifies
only those rows that it actually satisfies. The returned scheme keeps
its quantified names and its original constraint rows. -/
def anyAssignment (n : Nat) : Assignment n := fun _ _ => .any

theorem any_coherent (n : Nat) : Coherent (anyAssignment n) :=
  fun _ => ⟨trivial,trivial,fun _ depth q h => by cases depth <;> cases q <;> exact h⟩

private theorem any_mirror (n : Nat) (i : Fin n) :
    Mirrored (anyAssignment n .producer i) (anyAssignment n .demand i) :=
  ⟨trivial,trivial,fun _ depth q => by cases depth <;> cases q <;> rfl⟩

def checkCanonical (s : Scheme) : Bool :=
  verifyWitness s (anyAssignment s.parameters)

theorem canonical_live (s : Scheme) (hit : checkCanonical s = true) :
    ∃ t, s.Instance t :=
  ⟨_,verified_instance _ _ (any_coherent _) hit⟩

theorem canonical_closed (s : Scheme) (zero : s.parameters = 0)
    (rows : ∀ r ∈ s.bounds, supported r) :
    checkCanonical s = true ↔ ∃ t, s.Instance t := by
  unfold checkCanonical
  rw [zeroUnique zero (anyAssignment s.parameters)]
  simpa only [checkPacket,zero,dite_true] using check_packet_iff s zero rows

private theorem any_signature (s : Signature) : checkCanonical (signatureScheme s) = true := by
  have proof := annotation_mirrored (anyAssignment s.parameters) (any_mirror s.parameters) s.body
  have valid := (valid_iff _).mpr proof.1
  change (validTy (positive (anyAssignment s.parameters) s.body) && true) = true
  simpa only [positive, Bool.and_true] using valid

private theorem any_atom (env : Env) (e : Expr) (s : Scheme) (ret : inferAtom env e = .ok s) :
    checkCanonical s = true := by
  cases e <;> try (simp [inferAtom] at ret)
  case var i =>
    cases h : env.locals[i]? with
    | none => simp [h] at ret
    | some sig =>
      have eq : signatureScheme sig = s := by simpa [h] using ret
      subst s
      exact any_signature sig
  case lit v =>
    have eq : literalScheme v = s := by simpa [inferAtom] using ret
    subst s
    cases v <;> rfl
  case ctor f t =>
    cases h : env.enums[f]? with
    | none => simp [h] at ret
    | some decl =>
      cases found : decl.constructors[t]? with
      | none => simp [h,found] at ret
      | some args =>
        have eq : signatureScheme (decl.signature f args) = s := by simpa [h,found] using ret
        subst s
        exact any_signature _

private theorem certificate_iff (s : Scheme) (x : Assignment s.parameters)
    (scope : ∀ r ∈ s.bounds, supported r) : verifyWitness s x = true ↔
      (s.body.subst x).Valid ∧ ∀ r ∈ s.bounds, Centers.Holds x r := by
  simp only [verifyWitness,Bool.and_eq_true,valid_iff,List.all_eq_true]
  exact and_congr_right fun _ => ⟨
    fun h r mem => (supported_check_iff _ r (scope r mem)).mp (h r mem),
    fun h r mem => (supported_check_iff _ r (scope r mem)).mpr (h r mem)⟩



/- Read a possible closed annotation from an actual slot. At an
invariant subslot its lower endpoint is tried as the point; this
proposal itself does not assert that the original interval is a
point. The exact verifier will check all the original rows. -/
mutual
  private def readAnnotation {p : Polarity} : Ty Empty p → Option (AnnotationTy (Fin 0))
    | .param name => nomatch name
    | .int => some .int
    | .bool => some .bool
    | .unit => some .unit
    | .never => some .never
    | .any => some .any
    | .union _ _ | .inter _ _ => none
    | .arrow d r => do
        let left ← readAnnotation d
        let right ← readAnnotation r
        pure (.arrow left right)
    | .record fields => (readFields fields).map .record
    | .tycon f args => (readArgs args).map (.applied f)
  termination_by structural ty => ty

  private def readArgs {p : Polarity} : TyArgs Empty p → Option (List (Variance × AnnotationTy (Fin 0)))
    | .nil => some []
    | .cov a tail => do
        let arg ← readAnnotation a
        let next ← readArgs tail
        pure ((.covariant,arg) :: next)
    | .contra a tail => do
        let arg ← readAnnotation a
        let next ← readArgs tail
        pure ((.contravariant,arg) :: next)
    | .inv lo _ tail => do
        let arg ← readAnnotation lo
        let next ← readArgs tail
        pure ((.invariant,arg) :: next)
    | .unused tail => (readArgs tail).map ((.unused,.any) :: ·)
  termination_by structural args => args

  private def readFields {p : Polarity} : RecordTy Empty p → Option (List (Nat × AnnotationTy (Fin 0)))
    | .nil => some []
    | .cons label a tail => do
        let arg ← readAnnotation a
        let next ← readFields tail
        pure ((label,arg) :: next)
  termination_by structural list => list
end


private abbrev Proposal (n : Nat) :=
  Fin n × Polarity × AnnotationTy (Fin 0)

private def requiredField {α : Type} {p : Polarity} (label : Nat) :
    RecordTy α p → Option (Ty α p)
  | .nil => none
  | .cons atLabel t more => if label = atLabel then some t else requiredField label more

/- Walk the signed structure of a closed/open comparison. A producer
endpoint gives a lower candidate; a demand endpoint gives an upper
candidate. Extending on function domains and contravariant positions
switches the comparison direction. At an invariant position the
endpoint paths cross. These are proposals, not discharges of rows. -/
mutual
  private def collect {n : Nat} {p q : Polarity} :
      Ty Empty p → Ty (Fin n) q → List (Proposal n)
    | known, .param name =>
        (readAnnotation known).toList.map (fun a => (name,p,a))
    | .arrow actual out, .arrow wanted more =>
        collect actual wanted ++ collect out more
    | .tycon f actual, .tycon g wanted =>
        if f == g then collectSlots actual wanted else []
    | .record actual, .record wanted => collectFields actual wanted
    | .union a b, wanted | .inter a b, wanted =>
        collect a wanted ++ collect b wanted
    | _, _ => []
  termination_by structural known _ => known

  private def collectSlots {n : Nat} {p q : Polarity} :
      TyArgs Empty p → TyArgs (Fin n) q → List (Proposal n)
    | .cov a as, .cov b bs | .contra a as, .contra b bs =>
        collect a b ++ collectSlots as bs
    | .inv lo hi as, .inv l h bs =>
        collect lo h ++ collect hi l ++ collectSlots as bs
    | .unused as, .unused bs => collectSlots as bs
    | _, _ => []
  termination_by structural known _ => known

  private def collectFields {n : Nat} {p q : Polarity} :
      RecordTy Empty p → RecordTy (Fin n) q → List (Proposal n)
    | .nil, _ => []
    | .cons label a as, wanted =>
        match requiredField label wanted with
        | some b => collect a b ++ collectFields as wanted
        | none => collectFields as wanted
  termination_by structural known _ => known
end

private def openAnchors {n : Nat} : Bound (Fin n) → List (Proposal n)
  | .accepts known wanted => collect (known.subst (anyAssignment n)) wanted
  | _ => []

private def centreAt {n : Nat} (anchors : List (Proposal n)) (i : Fin n) :
    AnnotationTy (Fin 0) :=
  let upper := anchors.findSome? (fun (j,pol,a) =>
    if j = i then match pol with | .demand => some a | .producer => none else none)
  upper.getD .any

private def anchoredAssignment (s : Scheme) : Assignment s.parameters :=
  let anchors := s.bounds.flatMap openAnchors
  fun p i => ((centreAt anchors i).toTy p).subst (anyAssignment 0)

private def mergedCentreAt {n : Nat} (anchors : List (Proposal n)) (i : Fin n) :
    AnnotationTy (Fin 0) :=
  match centreAt anchors i with
  | .record _ =>
    .record (anchors.flatMap fun (j,pol,a) =>
      if j = i then
        match pol,a with
        | .demand,.record fields => fields
        | _,_ => []
      else [])
  | other => other

private def mergedAssignment (s : Scheme) : Assignment s.parameters :=
  let anchors := s.bounds.flatMap openAnchors
  fun p i => ((mergedCentreAt anchors i).toTy p).subst (anyAssignment 0)

theorem closed_annotation_mirrored (a : AnnotationTy (Fin 0)) :
    Mirrored ((a.toTy .producer).subst (anyAssignment 0))
      ((a.toTy .demand).subst (anyAssignment 0)) :=
  annotation_mirrored (anyAssignment 0) (any_mirror 0) a

private theorem anchored_coherent (s : Scheme) : Coherent (anchoredAssignment s) := by
  intro i
  have mir := closed_annotation_mirrored (centreAt (s.bounds.flatMap openAnchors) i)
  exact ⟨mir.2.1,mir.1,fun t n q h => (mir.2.2 t n q).mp h⟩

private theorem merged_coherent (s : Scheme) : Coherent (mergedAssignment s) := by
  intro i
  have mir := closed_annotation_mirrored (mergedCentreAt (s.bounds.flatMap openAnchors) i)
  exact ⟨mir.2.1,mir.1,fun t n q h => (mir.2.2 t n q).mp h⟩

private abbrev ClosedAnn := AnnotationTy (Fin 0)
private abbrev AnnFields := List (Nat × ClosedAnn)

private def compiledPositive (a : ClosedAnn) : MonoTy := positive (anyAssignment 0) a
private def compiledNegative (a : ClosedAnn) : Demand := negative (anyAssignment 0) a

private def sameEmpty (a b : ClosedAnn) : Bool :=
  guarantees (compiledPositive a) (compiledNegative b) &&
  guarantees (compiledPositive b) (compiledNegative a)

private def annField (key : Nat) : AnnFields → Option ClosedAnn
  | [] => none
  | (k,a) :: tail => if k = key then some a else annField key tail

private def eraseField (key : Nat) : AnnFields → AnnFields
  | [] => []
  | (k,a) :: tail => if k = key then eraseField key tail else (k,a) :: eraseField key tail

/-- Merge first-written field requirements, not the stored duplicate labels.
Consuming the right label once makes every later left duplicate invisible. -/
private def fuseFields (fuse : ClosedAnn → ClosedAnn → Option ClosedAnn) :
    AnnFields → AnnFields → Option AnnFields
  | [], right => some right
  | (k,a) :: tail, right =>
      match annField k right with
      | none => (fuseFields fuse tail right).map ((k,a) :: ·)
      | some b => do
        let c ← fuse a b
        let rest ← fuseFields fuse tail (eraseField k right)
        pure ((k,c) :: rest)

private def stronger (a b : ClosedAnn) : Bool :=
  guarantees (compiledPositive a) (compiledNegative b)

private def fuseUpper : Nat → ClosedAnn → ClosedAnn → Option ClosedAnn
  | 0, _, _ => none
  | depth+1, a, b =>
      if stronger a b then some a else if stronger b a then some b else
      match a,b with
      | .record left,.record right =>
          (fuseFields (fuseUpper depth) left right).map .record
      | .arrow x l,.arrow y r =>
          if sameEmpty x y then (fuseUpper depth l r).map (.arrow x)
          else none
      | _,_ => none
termination_by structural fuel _ _ => fuel

def jointlyRefine (a b : AnnotationTy (Fin 0)) : Option (AnnotationTy (Fin 0)) :=
  fuseUpper (nodes (compiledNegative a) + nodes (compiledNegative b)) a b

/-- Fold exact closed-demand fusions in written order. -/
def jointlyRefineMany (upper : List (AnnotationTy (Fin 0))) : Option (AnnotationTy (Fin 0)) :=
  upper.foldlM jointlyRefine .any

private def jointCentreAt {n : Nat} (anchors : List (Proposal n)) (i : Fin n) :
    Option ClosedAnn :=
  jointlyRefineMany (anchors.filterMap fun (j,p,a) =>
    if j = i then
      match p,a with
      | .demand,.any => none
      | .demand,a => some a
      | .producer,_ => none
    else none)

private def jointAssignment (s : Scheme) : Assignment s.parameters :=
  let anchors := s.bounds.flatMap openAnchors
  fun p i => (((jointCentreAt anchors i).getD (mergedCentreAt anchors i)).toTy p).subst (anyAssignment 0)

private theorem joint_coherent (s : Scheme) : Coherent (jointAssignment s) := by
  intro i
  have mir := annotation_mirrored (anyAssignment 0) (any_mirror 0)
    ((jointCentreAt (s.bounds.flatMap openAnchors) i).getD
      (mergedCentreAt (s.bounds.flatMap openAnchors) i))
  exact ⟨mir.2.1,mir.1,fun t n q h => (mir.2.2 t n q).mp h⟩

/-- The given closed demand also supplies signed proposals for an
open producer. A polarity flip inside a slot is still read from the
endpoint itself. The exact certificate never promotes a proposal to
a solved row. -/
private def reverseAnchors {n : Nat} : Bound (Fin n) → List (Proposal n)
  | .accepts source demand => collect (demand.subst (anyAssignment n)) source
  | _ => []

private def allDirectionAssignment (s : Scheme) : Assignment s.parameters :=
  let anchors := s.bounds.flatMap fun r => openAnchors r ++ reverseAnchors r
  fun p i => (((jointCentreAt anchors i).getD (mergedCentreAt anchors i)).toTy p).subst (anyAssignment 0)

private theorem all_direction_coherent (s : Scheme) : Coherent (allDirectionAssignment s) := by
  intro i
  let anchors := s.bounds.flatMap fun r => openAnchors r ++ reverseAnchors r
  have mir := annotation_mirrored (anyAssignment 0) (any_mirror 0)
    ((jointCentreAt anchors i).getD (mergedCentreAt anchors i))
  exact ⟨mir.2.1,mir.1,fun t n q h => (mir.2.2 t n q).mp h⟩

private def remainingEdges {n : Nat} (next : Fin n → List (Fin n)) :
    List (Fin n) → Nat
  | [] => 0
  | i :: tail => (next i).length + remainingEdges next tail

private def flowBudget {n : Nat} (next : Fin n → List (Fin n))
    (unseen todo : List (Fin n)) : Nat :=
  todo.length + remainingEdges next unseen + 1

/-- Compare the visible finite index with Nat's computable equality,
rather than using the generic Fin BEq instance. -/
private def hasName {n : Nat} (xs : List (Fin n)) (i : Fin n) : Bool :=
  xs.any fun j => j.val == i.val

private def eraseName {n : Nat} (xs : List (Fin n)) (i : Fin n) : List (Fin n) :=
  xs.eraseP fun j => j.val == i.val

private theorem hasName_iff {n : Nat} (xs : List (Fin n)) (i : Fin n) :
    hasName xs i = true ↔ i ∈ xs := by
  constructor
  · intro got
    obtain ⟨j,mem,same⟩ := List.any_eq_true.mp got
    exact Fin.ext (beq_iff_eq.mp same) ▸ mem
  · intro mem
    exact List.any_eq_true.mpr ⟨i,mem,by simp⟩

private theorem eraseName_eq {n : Nat} (xs : List (Fin n)) (i : Fin n) :
    eraseName xs i = xs.erase i := by
  rw [List.erase_eq_eraseP']
  unfold eraseName
  congr 1

/-- Worklist for a finite graph on the packet's names. The structurally
recursive counter is given by queued edges and not-yet-queued edges.
It falls by one per pop, even when that pop discovers a cycle. -/
private def remainderFuel {n : Nat} (next : Fin n → List (Fin n)) :
    Nat → List (Fin n) → List (Fin n) → List (Fin n)
  | 0, unseen, _ => unseen
  | _+1, unseen, [] => unseen
  | fuel+1, unseen, i :: tail =>
    if hasName unseen i then remainderFuel next fuel (eraseName unseen i) (next i ++ tail)
    else remainderFuel next fuel unseen tail

private def remainder {n : Nat} (next : Fin n → List (Fin n))
    (unseen todo : List (Fin n)) : List (Fin n) :=
  remainderFuel next (flowBudget next unseen todo) unseen todo

private def bareEdges {n : Nat} (rows : List (Bound (Fin n))) : List (Fin n × Fin n) :=
  rows.filterMap fun
    | .accepts (.param left) (.param right) => some (left,right)
    | _ => none

mutual
  /-- Read variable implications along signed observations. A slot
  may contribute both crossed edges. The original rows are retained. -/
  private def typeEdges {n : Nat} : Nat → Ty (Fin n) .producer → Ty (Fin n) .demand →
      List (Fin n × Fin n)
    | 0, _, _ => []
    | _+1, .param a, .param b => [(a,b)]
    | h+1, .union l r, b => typeEdges h l b ++ typeEdges h r b
    | h+1, a, .inter l r => typeEdges h a l ++ typeEdges h a r
    | h+1, .arrow a b, .arrow c d => typeEdges h c a ++ typeEdges h b d
    | h+1, .tycon f a, .tycon g b => if f == g then slotEdges h a b else []
    | _,_,_ => []
  termination_by structural k _ _ => k

  private def slotEdges {n : Nat} : Nat → TyArgs (Fin n) .producer → TyArgs (Fin n) .demand →
      List (Fin n × Fin n)
    | 0,_,_ => []
    | h+1,.cov a as,.cov b bs => typeEdges h a b ++ slotEdges h as bs
    | h+1,.contra a as,.contra b bs => typeEdges h b a ++ slotEdges h as bs
    | h+1,.inv l u as,.inv l' u' bs => (typeEdges h l u' ++ typeEdges h l' u) ++ slotEdges h as bs
    | h+1,.unused as,.unused bs => slotEdges h as bs
    | _,_,_ => []
  termination_by structural k _ _ => k
end

private def structuralEdges {n : Nat} (rows : List (Bound (Fin n))) : List (Fin n × Fin n) :=
  rows.flatMap fun
    | .accepts a b => typeEdges (nodes a + nodes b + 1) a b
    | _ => []

private def successors {n : Nat} (edges : List (Fin n × Fin n)) (i : Fin n) : List (Fin n) :=
  edges.filterMap fun (left,right) => if left = i then some right else none

private def distinctNames {n : Nat} : List (Fin n) → List (Fin n)
  | [] => []
  | i :: more =>
      if hasName more i then distinctNames more else i :: distinctNames more

private theorem distinctNames_exact {n : Nat} (names : List (Fin n)) (i : Fin n) :
    i ∈ distinctNames names ↔ i ∈ names := by
  induction names with
  | nil => rfl
  | cons h tail ih =>
    by_cases duplicate : h ∈ tail
    · simp only [distinctNames,hasName_iff,ite_eq_left duplicate,ih,List.mem_cons]
      constructor
      · exact Or.inr
      · rintro (rfl | member)
        · exact duplicate
        · exact member
    · simp [distinctNames,hasName_iff,duplicate,ih]

private def cachedSuccessors {n : Nat} (edges : List (Fin n × Fin n)) : Fin n → List (Fin n) :=
  let neighbors := Vector.ofFn fun i => distinctNames (successors edges i)
  fun i => neighbors[i.val]

private theorem cachedSuccessors_exact {n : Nat} (edges : List (Fin n × Fin n)) (i j : Fin n) :
    j ∈ cachedSuccessors edges i ↔ j ∈ successors edges i := by
  cases i
  simp only [cachedSuccessors,Vector.getElem_ofFn,distinctNames_exact]

private def propagateAnchors {n : Nat} (next : Fin n → List (Fin n))
    (anchors : List (Proposal n)) (i : Fin n) : List (Proposal n) :=
  let missing := remainder next (List.finRange n) [i]
  anchors.filterMap fun (j,p,a) => if hasName missing j then none else some (i,p,a)

/-- Cache the selected centre and its two compiled views once per
name. Verification reads one vector cell per occurrence, not the
whole path search again. -/
private def cachedAssignment {n : Nat} (select : Fin n → ClosedAnn) : Assignment n :=
  let cache := Vector.ofFn fun i =>
    let a := select i
    (compiledPositive a,compiledNegative a)
  fun p i => match p with
    | .producer => cache[i.val].1
    | .demand => cache[i.val].2

private theorem cached_views {n : Nat} (select : Fin n → ClosedAnn) (i : Fin n) :
    (cachedAssignment select .producer i = compiledPositive (select i)) ∧
    (cachedAssignment select .demand i = compiledNegative (select i)) := by
  cases i
  simp only [cachedAssignment,Vector.getElem_ofFn,and_self]

private theorem cached_coherent {n : Nat} (select : Fin n → ClosedAnn) :
    Coherent (cachedAssignment select) := by
  intro i
  obtain ⟨left,right⟩ := cached_views select i
  rw [left,right]
  have mir := closed_annotation_mirrored (select i)
  exact ⟨mir.2.1,mir.1,fun t n q h => (mir.2.2 t n q).mp h⟩

private def flowAssignment (s : Scheme) (edges : List (Fin s.parameters × Fin s.parameters)) :
    Assignment s.parameters :=
  let anchors := s.bounds.flatMap fun r => openAnchors r ++ reverseAnchors r
  let next := cachedSuccessors edges
  cachedAssignment fun i =>
    let incoming := propagateAnchors next anchors i
    (jointCentreAt incoming i).getD (mergedCentreAt incoming i)

private theorem flow_coherent (s : Scheme) (edges : List (Fin s.parameters × Fin s.parameters)) :
    Coherent (flowAssignment s edges) := by
  unfold flowAssignment
  exact cached_coherent _

private def checkFlow (s : Scheme) : Bool :=
  let edges := structuralEdges s.bounds
  !edges.isEmpty && verifyWitness s (flowAssignment s edges)

private theorem flow_live (s : Scheme) (checked : checkFlow s = true) :
    ∃ t, s.Instance t :=
  ⟨_,verified_instance s _ (flow_coherent s (structuralEdges s.bounds))
    (Bool.and_eq_true_iff.mp checked).2⟩

/-- Verify the canonical substitution first, then reverse-path
proposals, then the joint record fields of those proposals. We always
check the original whole packet. Failure does not assert
unsatisfiability for arbitrary open variables. -/
def checkOpen (s : Scheme) : Bool :=
  checkCanonical s || (verifyWitness s (anchoredAssignment s) ||
    (verifyWitness s (mergedAssignment s) || (verifyWitness s (jointAssignment s) ||
      (verifyWitness s (allDirectionAssignment s) || checkFlow s))))

theorem open_live (s : Scheme) (checked : checkOpen s = true) :
    ∃ t, s.Instance t := by
  rcases Bool.or_eq_true_iff.mp checked with first | anchored
  · exact canonical_live s first
  · rcases Bool.or_eq_true_iff.mp anchored with first | joint
    · exact ⟨_,verified_instance s _ (anchored_coherent s) first⟩
    · rcases Bool.or_eq_true_iff.mp joint with legacy | fused
      · exact ⟨_,verified_instance s _ (merged_coherent s) legacy⟩
      · rcases Bool.or_eq_true_iff.mp fused with forward | both
        · exact ⟨_,verified_instance s _ (joint_coherent s) forward⟩
        · rcases Bool.or_eq_true_iff.mp both with localBoth | flow
          · exact ⟨_,verified_instance s _ (all_direction_coherent s) localBoth⟩
          · exact flow_live s flow

theorem open_closed (s : Scheme) (zero : s.parameters = 0)
    (rows : ∀ r ∈ s.bounds, supported r) :
    checkOpen s = true ↔ ∃ t, s.Instance t := by
  refine ⟨open_live s,?_⟩
  intro inst
  exact Bool.or_eq_true_iff.mpr (.inl ((canonical_closed s zero rows).mpr inst))

#print axioms checkOpen

end Ground

/-- Bottom supplies every valid producer target under declarative
subsumption. This fact uses the frozen observations at every table. -/
private theorem never_subtype (t : MonoTy) (valid : t.Valid) : Subtype (Ty.never : MonoTy) t := by
  refine ⟨trivial,valid,?_⟩
  intro table d fit
  exact ⟨trivial,fit.2.1,fun n test _ => by cases n <;> cases test <;> exact True.intro⟩

private def rawNever (s : Scheme) : Bool :=
  match s.body with
  | .never => true
  | _ => false

private def bottomScheme : Scheme := ⟨0,[],.never⟩

private theorem bot_instance : bottomScheme.Instance .never :=
  ⟨trivial,Ground.zeroAssignment rfl,Ground.zeroCoherent rfl,(fun _ mem => nomatch mem),rfl⟩

private theorem bot_only (t : MonoTy) (h : bottomScheme.Instance t) : t = .never := by
  obtain ⟨_,_,_,_,eq⟩ := h
  exact eq.symm

private theorem raw_never_instance (s : Scheme) (h : rawNever s = true) (t : MonoTy)
    (inst : s.Instance t) : t = .never := by
  obtain ⟨_,x,_,_,eq⟩ := inst
  cases body : s.body <;> simp [rawNever,body] at h <;> simp [body,Ty.subst] at eq
  exact eq.symm

private theorem emit_not_never (f a s : Scheme) (emit : Application.emit f a = some s) :
    rawNever f = false := by
  cases h : f.body <;> simp_all [Application.emit,rawNever]

private theorem zero_never_iff (s : Scheme) (closed : s.parameters = 0) (inst : s.Instance .never) :
    rawNever s = true := by
  obtain ⟨_,x,_,_,ret⟩ := inst
  cases h : s.body <;> simp [rawNever,h,Ty.subst] at ret ⊢
  rename_i i
  exact Fin.elim0 (i.cast closed)

private theorem bottom_application_typing (env : Env) (f a : Expr)
    (fn : Typing env f .never) (t : MonoTy) (valid : t.Valid) (arg : Typing env a t) :
    Typing env (.app f a) .never := by
  apply LocalTyping.app (input := .any)
  · exact LocalTyping.subsume fn (never_subtype (.arrow .any .never) ⟨trivial,trivial⟩)
  · exact LocalTyping.check arg ⟨valid,trivial,Ground.type_any CastTable.empty t⟩


namespace Application

/-- A callable producer union consumes a common argument satisfying the
intersection of all domains, then returns the union of all results.
No branch is assigned its own instantiation of the argument. -/
private def callableView {α : Type} {p : Polarity} :
    Ty α p → Option (Ty α p.flip × Ty α p)
  | .arrow a b => some (a,b)
  | .never => some (.any,.never)
  | .union left right => do
      let (a,b) ← callableView left
      let (c,d) ← callableView right
      pure (.inter a c,.union b d)
  | _ => none
termination_by structural t => t

private theorem callableView_subst {α β : Type} {p : Polarity}
    (x : (p : Polarity) → α → Ty β p) (t : Ty α p) (a : Ty α p.flip) (b : Ty α p)
    (hit : callableView t = some (a,b)) :
    callableView (t.subst x) = some (a.subst x,b.subst x) := by
  cases t <;> try contradiction
  case arrow d r =>
    cases Option.some.inj hit
    rfl
  case never =>
    cases Option.some.inj hit
    rfl
  case union l r =>
    cases vl : callableView l with
    | none => simp [callableView,vl] at hit
    | some lr =>
      obtain ⟨dl,rl⟩ := lr
      cases vr : callableView r with
      | none => simp [callableView,vl,vr] at hit
      | some rr =>
        obtain ⟨dr,rr⟩ := rr
        have eq : (Ty.inter dl dr,Ty.union rl rr) = (a,b) := by
          simpa [callableView,vl,vr,Polarity.flip] using hit
        cases eq
        simp only [Ty.subst,callableView,callableView_subst x l dl rl vl,
          callableView_subst x r dr rr vr]
        rfl
termination_by structural t

private theorem arrow_observation_weakening {a d : Demand} {b r : MonoTy}
    (aOK : a.Valid) (dOK : d.Valid) (bOK : b.Valid) (rOK : r.Valid)
    (argument : Guarantees CastTable.empty d a) (result : ∀ t, Guarantees t b r) :
    Subtype (.arrow a b) (.arrow d r) := by
  refine ⟨⟨aOK,bOK⟩,⟨dOK,rOK⟩,fun t q used =>
    ⟨⟨aOK,bOK⟩,used.2.1,?_⟩⟩
  intro n probe need
  have hit := used.2.2 n probe need
  cases probe <;> try (cases n <;> exact hit)
  case call v test =>
    cases n with
    | zero => exact ⟨trivial,result t 0 test hit.2⟩
    | succ k => exact ⟨fun p h => hit.1 p (argument k p h),result t (k+1) test hit.2⟩

private theorem arrow_left_join (a d : Demand) (b r : MonoTy)
    (av : a.Valid) (dv : d.Valid) (bv : b.Valid) (rv : r.Valid) :
    Subtype (.arrow a b) (.arrow (.inter a d) (.union b r)) :=
  arrow_observation_weakening av ⟨av,dv⟩ bv ⟨bv,rv⟩
    (fun _ _ h => Centers.inter_observes.mpr (.inl h))
    (fun _ _ _ h => (Centers.union_observes.mp h).1)

private theorem arrow_right_join (a d : Demand) (b r : MonoTy)
    (av : a.Valid) (dv : d.Valid) (bv : b.Valid) (rv : r.Valid) :
    Subtype (.arrow d r) (.arrow (.inter a d) (.union b r)) :=
  arrow_observation_weakening dv ⟨av,dv⟩ rv ⟨bv,rv⟩
    (fun _ _ h => Centers.inter_observes.mpr (.inr h))
    (fun _ _ _ h => (Centers.union_observes.mp h).2)

private def CallableSound : {p : Polarity} → Ty Empty p → Prop
  | .demand, _ => True
  | .producer, t => ∀ a b, callableView t = some (a,b) →
      (t.Valid ↔ a.Valid ∧ b.Valid) ∧ (t.Valid → Subtype t (.arrow a b))

private theorem callable_sound {p : Polarity} (t : Ty Empty p) : CallableSound t := by
  apply Ty.rec
    (motive_1 := fun _ t => CallableSound t)
    (motive_2 := fun _ _ => True) (motive_3 := fun _ _ => True) (t := t)
  all_goals try (intros; exact True.intro)
  case arrow =>
    intro pp a b _ _
    cases pp
    · intro d r hit
      cases Option.some.inj hit
      exact ⟨Iff.rfl,subRefl _⟩
    · exact trivial
  case never =>
    intro pp
    cases pp
    · intro d r hit
      cases Option.some.inj hit
      exact ⟨⟨fun _ => ⟨trivial,trivial⟩,fun _ => trivial⟩,
        fun _ => never_subtype _ ⟨trivial,trivial⟩⟩
    · exact trivial
  case union =>
    intro l r left right a b hit
    cases vl : callableView l with
    | none => simp [callableView,vl] at hit
    | some lr =>
      obtain ⟨dl,rl⟩ := lr
      cases vr : callableView r with
      | none => simp [callableView,vl,vr] at hit
      | some rr =>
        obtain ⟨dr,rr⟩ := rr
        have eq : (Ty.inter dl dr,Ty.union rl rr) = (a,b) := by
          simpa [callableView,vl,vr,Polarity.flip] using hit
        cases eq
        obtain ⟨lv,ls⟩ := left _ _ vl
        obtain ⟨rv,rs⟩ := right _ _ vr
        constructor
        · change (l.Valid ∧ r.Valid) ↔ (dl.Valid ∧ dr.Valid) ∧ (rl.Valid ∧ rr.Valid)
          rw [lv,rv]
          exact ⟨fun h => ⟨⟨h.1.1,h.2.1⟩,⟨h.1.2,h.2.2⟩⟩,
            fun h => ⟨⟨h.1.1,h.2.1⟩,⟨h.1.2,h.2.2⟩⟩⟩
        · intro valid
          obtain ⟨da,ra⟩ := lv.mp valid.1
          obtain ⟨db,rb⟩ := rv.mp valid.2
          exact (DeferredCase.subtype_union_iff _ _ _).mpr
            ⟨subTrans (ls valid.1) (arrow_left_join _ _ _ _ da db ra rb),
             subTrans (rs valid.2) (arrow_right_join _ _ _ _ da db ra rb)⟩
  all_goals
    intro p
    cases p <;> intros <;> first | exact True.intro | simp [CallableSound,callableView]

private def fromView (f : Scheme) : Option Scheme :=
  match f.body with
  | .arrow _ _ => some f
  | body => (callableView body).map fun (d,r) => ⟨f.parameters,f.bounds,.arrow d r⟩

private def emitForCall (f a : Scheme) : Option Scheme :=
  (fromView f).bind (emit · a)

private theorem emitForCall_of_emit (f a s : Scheme) (emitted : emit f a = some s) :
    emitForCall f a = some s := by
  unfold emit at emitted
  split at emitted
  · rename_i d r body
    simpa [emitForCall,fromView,emit,body] using emitted
  · contradiction

private theorem fromView_description (f virtual : Scheme) (h : fromView f = some virtual) :
    ∃ d r, callableView f.body = some (d,r) ∧ virtual = ⟨f.parameters,f.bounds,.arrow d r⟩ := by
  unfold fromView at h
  split at h
  next d r shape =>
    have same : f = virtual := Option.some.inj h
    subst virtual
    refine ⟨d,r,by simp [shape,callableView],?_⟩
    cases f
    simp_all
  next b notArrow =>
    obtain ⟨⟨d,r⟩,read,eq⟩ := Option.map_eq_some_iff.mp h
    exact ⟨d,r,read,eq.symm⟩

private theorem virtual_instance_source (f virtual : Scheme) (h : fromView f = some virtual)
    (t : MonoTy) (inst : virtual.Instance t) :
    ∃ src, f.Instance src ∧ Subtype src t := by
  obtain ⟨a,b,shown,rfl⟩ := fromView_description f virtual h
  obtain ⟨valid,x,ok,rows,returned⟩ := inst
  change Ty.arrow (a.subst x) (b.subst x) = t at returned
  subst t
  have semantics := callable_sound (f.body.subst x) _ _
    (callableView_subst x f.body a b shown)
  have v : (f.body.subst x).Valid := semantics.1.mpr valid
  refine ⟨_,⟨v,x,ok,?_,rfl⟩,semantics.2 v⟩
  intro row member
  cases row <;> exact rows _ member

private theorem emitForCall_sound (env : Env) (fn arg : Expr) (f a result : Scheme)
    (emitted : emitForCall f a = some result)
    (fp : ∀ t, f.Instance t → Typing env fn t)
    (ap : ∀ t, a.Instance t → Typing env arg t) :
    ∀ t, result.Instance t → Typing env (.app fn arg) t := by
  obtain ⟨virtual,chosen,parsed⟩ := Option.bind_eq_some_iff.mp emitted
  apply emitted_sound env fn arg virtual a result parsed _ ap
  intro t inst
  obtain ⟨src,ok,below⟩ := virtual_instance_source f virtual chosen t inst
  exact LocalTyping.subsume (fp src ok) below

end Application
namespace Ground

/-- A mirrored target turns the frozen all-table producer weakening
judgment into one executable closed demand check. This is not an
identification of same-polarity comparison with empty-table comparison
for arbitrary targets. -/
theorem mirrored_subtype_iff (source target : MonoTy) (test : Demand)
    (mirrored : Mirrored target test) :
    Subtype source target ↔ accepts source test = true := by
  rw [accepts_iff]
  constructor
  · intro sub
    apply sub.2.2 CastTable.empty test
    exact ⟨mirrored.1,mirrored.2.1,fun n q h => (mirrored.2.2 _ n q).mpr h⟩
  · intro accepted
    have every := (closed_polar_all_iff _ _).mp accepted.2.2
    refine ⟨accepted.1,mirrored.1,fun t d asked => ⟨accepted.1,asked.2.1,?_⟩⟩
    intro n q need
    exact every t n q ((mirrored.2.2 t n q).mp (asked.2.2 n q need))

end Ground

/-!
A case opens its fields as monomorphic bindings, not fresh polymorphic
signatures. A closed annotation is a computational representation of
one such binding. The following simulation transports a derivation
with nested binders and captured value definitions; it does not appeal
to inference to justify the change of local context.
-/

private def closedPayload (a : AnnotationTy (Fin 0)) : Signature := ⟨0,a⟩

private def payloadType (a : AnnotationTy (Fin 0)) : MonoTy :=
  positive (Ground.anyAssignment 0) a

private theorem closed_payload_instance (a : AnnotationTy (Fin 0)) (t : MonoTy) :
    (closedPayload a).Instance t ↔ t = payloadType a := by
  change (signatureScheme (closedPayload a)).Instance t ↔ _
  constructor
  · rintro ⟨_,x,_,_,eq⟩
    have same : x = Ground.anyAssignment 0 := by
      funext _ i
      exact Fin.elim0 i
    subst x
    exact eq.symm
  · intro eq
    subst t
    refine ⟨(Ground.closed_annotation_mirrored a).1,Ground.anyAssignment 0,
      Ground.any_coherent 0,?_,rfl⟩
    intro _ member
    cases member

mutual
  private inductive BindingLift : Binding → Binding → Prop
    | keep (b : Binding) : BindingLift b b
    | strengthen {old source : MonoTy} : Subtype source old →
        BindingLift (.mono old) (.mono source)
    | readPayload (a : AnnotationTy (Fin 0)) :
        BindingLift (.mono (payloadType a)) (.signature (closedPayload a))
    | writePayload (a : AnnotationTy (Fin 0)) :
        BindingLift (.signature (closedPayload a)) (.mono (payloadType a))
    | capture {e : Expr} {old new : List Binding} : ContextLift old new →
        BindingLift (.poly e old) (.poly e new)

  private inductive ContextLift : List Binding → List Binding → Prop
    | nil : ContextLift [] []
    | cons {a b old new} :
        BindingLift a b → ContextLift old new → ContextLift (a::old) (b::new)
end

private theorem lift_lookup {old new : List Binding} (relation : ContextLift old new)
    (i : Nat) (b : Binding) (hit : old[i]? = some b) :
    ∃ reached, new[i]? = some reached ∧ BindingLift b reached := by
  induction i generalizing old new with
  | zero =>
    cases relation with
    | nil => simp at hit
    | @cons h h' tail tail' head more =>
      have eq : h = b := by simpa using hit
      subst b
      exact ⟨h',rfl,head⟩
  | succ j ih =>
    cases relation with
    | nil => simp at hit
    | @cons h h' tail tail' head more =>
      exact ih more hit

private theorem lift_same_prefix (front : List Binding) {old new : List Binding}
    (relation : ContextLift old new) : ContextLift (front ++ old) (front ++ new) := by
  induction front with
  | nil => exact relation
  | cons b rest ih => exact .cons (.keep b) ih

private theorem lift_context_refl (ctx : List Binding) : ContextLift ctx ctx := by
  induction ctx with
  | nil => exact .nil
  | cons b rest ih => exact .cons (.keep b) ih

private theorem lift_payloads (args : List (AnnotationTy (Fin 0))) {old new : List Binding}
    (relation : ContextLift old new) :
    ContextLift ((args.map (fun a => Binding.mono (payloadType a))) ++ old)
      ((args.map (fun a => Binding.signature (closedPayload a))) ++ new) ∧
    ContextLift ((args.map (fun a => Binding.signature (closedPayload a))) ++ old)
      ((args.map (fun a => Binding.mono (payloadType a))) ++ new) := by
  induction args with
  | nil => exact ⟨relation,relation⟩
  | cons a tail ih => exact ⟨.cons (.readPayload a) ih.1,.cons (.writePayload a) ih.2⟩

private def TransportRead (enums : List EnumDecl) (b : Binding) {p : Polarity} (type : Ty Empty p) : Prop :=
  ∀ b', BindingLift b b' → ∀ Γ i, Γ[i]? = some b' →
    LocalTyping enums Γ (.var i) type

/-- A change of representation at a local is preserved through the
frozen declarative rules, including through a capture made by value let.
A mono strengthening uses the spec's subsumption after the local read. -/
private theorem transport_context {enums : List EnumDecl} {ctx : List Binding}
    {e : Expr} {p : Polarity} {t : Ty Empty p} (typed : LocalTyping enums ctx e t) :
    ∀ ctx', ContextLift ctx ctx' → LocalTyping enums ctx' e t := by
  induction typed using LocalTyping.rec
    (motive_2 := fun b {_} t _ => TransportRead enums b t)
    (motive_3 := fun Γ fields t _ => ∀ Δ, ContextLift Γ Δ → FieldsTyping enums Δ fields t)
    (motive_4 := fun Γ input arms t _ => ∀ Δ, ContextLift Γ Δ → ArmsTyping enums Δ input arms t)
  case var lookup _ ih =>
    intro Δ rel
    obtain ⟨b,hit,equivalence⟩ := lift_lookup rel _ _ lookup
    exact ih b equivalence Δ _ hit
  case lit => intro _ _; exact .lit
  case lam ok _ ih =>
    intro Δ rel
    exact .lam ok (ih _ (.cons (.keep _) rel))
  case app _ _ ihF ihA =>
    intro Δ rel
    exact .app (ihF Δ rel) (ihA Δ rel)
  case letValue hv _ _ ihRight ihBody =>
    intro Δ rel
    exact .letValue hv (ihRight Δ rel) (ihBody _ (.cons (.capture rel) rel))
  case letMono _ _ ihR ihB =>
    intro Δ rel
    exact .letMono (ihR Δ rel) (ihB _ (.cons (.keep _) rel))
  case record _ ih =>
    intro Δ rel
    exact .record (ih Δ rel)
  case field _ ih =>
    intro Δ rel
    exact .field (ih Δ rel)
  case ctor ed tag inst =>
    intro Δ _
    exact .ctor ed tag inst
  case caseE _ nonempty covered _ scrut arm =>
    intro Δ rel
    exact .caseE (scrut Δ rel) nonempty covered (arm Δ rel)
  case subsume _ sub ih =>
    intro Δ rel
    exact .subsume (ih Δ rel) sub
  case check _ fit ih =>
    intro Δ rel
    exact .check (ih Δ rel) fit
  case mono type =>
    intro b rel Γ i hit
    cases rel with
    | keep => exact .var hit .mono
    | strengthen below => exact .subsume (.var hit .mono) below
    | readPayload a => exact .var hit (.signature ((closed_payload_instance a _).mpr rfl))
  case parameter valid all =>
    intro b rel Γ i hit
    cases rel
    exact .var hit (.parameter valid all)
  case signature inst =>
    intro b rel Γ i hit
    cases rel with
    | keep => exact .var hit (.signature inst)
    | writePayload a =>
      rw [(closed_payload_instance a _).mp inst]
      exact .var hit .mono
  case poly typed ih =>
    intro b rel Γ i hit
    cases rel with
    | keep => exact .var hit (.poly typed)
    | capture rel => exact .var hit (.poly (ih _ rel))
  all_goals intros
  all_goals try (exact .nil)
  all_goals first
    | (apply FieldsTyping.cons <;> apply_assumption)
    | (apply ArmsTyping.cons
       · assumption
       · apply_assumption <;> first | assumption | exact lift_same_prefix _ (by assumption)
       · apply_assumption <;> assumption)
  all_goals assumption

/-- The branch inferrer may use closed signatures as the executable
representation of its already-fixed monomorphic payloads. This
bidirectional bridge applies to every declarative body, not just a
variable reading the new head binding. -/
theorem typing_with_fixed_payloads (env : Env) (args : List (AnnotationTy (Fin 0)))
    (body : Expr) (target : MonoTy) :
    Typing {env with locals := args.map closedPayload ++ env.locals} body target ↔
      LocalTyping env.enums
        ((args.map (fun a => Binding.mono (payloadType a))) ++ env.locals.map Binding.signature)
          body target := by
  change LocalTyping env.enums ((args.map closedPayload ++ env.locals).map Binding.signature) body target ↔ _
  rw [List.map_append,List.map_map]
  let relations := lift_payloads args (lift_context_refl (env.locals.map Binding.signature))
  exact ⟨fun h => transport_context h _ relations.2,fun h => transport_context h _ relations.1⟩

#print axioms typing_with_fixed_payloads

private def caseHead (s : Scheme) : Option Nat :=
  match s.body with
  | .tycon family .nil => some family
  | _ => none

private def payloadEnv (env : Env) (fields : List (AnnotationTy (Fin 0))) : Env :=
  {env with locals := fields.map closedPayload ++ env.locals}

/-- In the nullary-family path the declaration itself fixes every
payload type. Constructor selection does not instantiate an arm-local
type variable. -/
private def armPayload (env : Env) (head : Option Nat) :
    Pattern → Option (List (AnnotationTy (Fin 0)))
  | .wildcard => some []
  | .bind => none
  | .ctor family tag arity =>
    if head == some family then
      match env.enums[family]? with
      | some ⟨[],ctors⟩ => do
        let fields ← ctors[tag]?
        if fields.length == arity then some fields else none
      | _ => none
    else none

private theorem selected_payloads (env : Env) (head : Option Nat)
    (family tag arity : Nat) (fields : List (AnnotationTy (Fin 0)))
    (read : armPayload env head (.ctor family tag arity) = some fields) :
    head = some family ∧
      ∃ ctors : List (List (AnnotationTy (Fin 0))),
        env.enums[family]? = some ⟨[],ctors⟩ ∧ ctors[tag]? = some fields ∧ fields.length = arity := by
  by_cases same : head = some family
  · refine ⟨same,?_⟩
    cases declAt : env.enums[family]? with
    | none => simp [armPayload,same,declAt] at read
    | some decl =>
      obtain ⟨modes,ctors⟩ := decl
      cases modes with
      | cons md mds => simp [armPayload,same,declAt] at read
      | nil =>
        cases atTag : ctors[tag]? with
        | none => simp [armPayload,same,declAt,atTag] at read
        | some found =>
          by_cases ar : found.length = arity
          · have eq : found = fields := by simpa [armPayload,same,declAt,atTag,ar] using read
            subst fields
            exact ⟨ctors,rfl,atTag,ar⟩
          · simp [armPayload,same,declAt,atTag,ar] at read
  · simp [armPayload,same] at read

private def wildcardArm : Pattern → Bool
  | .wildcard => true
  | _ => false

private def matchesArmTag (family tag : Nat) : Pattern → Bool
  | .ctor haveFamily haveTag _ => haveFamily == family && haveTag == tag
  | _ => false

private def HeadAgrees (head : Option Nat) (input : MonoTy) : Prop :=
  ∀ family, head = some family → input = .nominal family

private theorem case_head_agrees {s : Scheme} {t : MonoTy} (inst : s.Instance t) :
    HeadAgrees (caseHead s) t := by
  intro f same
  obtain ⟨_,x,_,_,body⟩ := inst
  cases h : s.body <;> simp [caseHead,h] at same
  case tycon g as =>
    cases as <;> simp at same
    case nil =>
      subst g
      simpa [h,Ty.subst,TyArgs.subst] using body.symm

private def constructorFamily : Pattern → Option Nat
  | .ctor family _ _ => some family
  | _ => none

private def requestedHead (arms : List (Pattern × Expr)) : Option Nat :=
  arms.findSome? fun arm => constructorFamily arm.1

private def chooseCaseHead (s : Scheme) (arms : List (Pattern × Expr)) : Option Nat :=
  match caseHead s with
  | some family => some family
  | none =>
    match requestedHead arms with
    | none => none
    | some family =>
        if closed : s.parameters = 0 then
          if Ground.accepts (s.body.subst (Ground.zeroAssignment closed)) (.nominal family)
          then some family else none
        else none

private theorem choose_case_input {s : Scheme} {t : MonoTy}
    (inst : s.Instance t) (arms : List (Pattern × Expr)) :
    ∃ input, Subtype t input ∧ HeadAgrees (chooseCaseHead s arms) input := by
  have fromSource : HeadAgrees (caseHead s) t := case_head_agrees inst
  cases raw : caseHead s with
  | some family =>
    simp only [chooseCaseHead,raw]
    exact ⟨t,subRefl t inst.1,by simpa only [raw] using fromSource⟩
  | none =>
    cases desired : requestedHead arms with
    | none =>
      simp only [chooseCaseHead,raw,desired]
      exact ⟨t,subRefl t inst.1,fun _ absent => by cases absent⟩
    | some family =>
      simp only [chooseCaseHead,raw,desired]
      by_cases zero : s.parameters = 0
      · rw [dite_eq_left zero]
        by_cases good : Ground.accepts (s.body.subst (Ground.zeroAssignment zero))
            (.nominal family) = true
        · rw [ite_eq_left good]
          obtain ⟨_,x,_,_,body⟩ := inst
          rw [Ground.zeroUnique zero x] at body
          have tAccepts : Ground.accepts t (.nominal family) = true := by rw [← body]; exact good
          have mirror : Mirrored (Ty.nominal family : MonoTy) (Ty.nominal family : Demand) :=
            Ground.closed_annotation_mirrored (.nominal family)
          refine ⟨.nominal family,(Ground.mirrored_subtype_iff t _ _ mirror).mpr tAccepts,?_⟩
          intro f eq
          exact congrArg (Ty.nominal (p := .producer)) (Option.some.inj eq)
        · rw [ite_eq_right good]
          exact ⟨t,subRefl t inst.1,fun _ no => by cases no⟩
      · rw [dite_eq_right zero]
        exact ⟨t,subRefl t inst.1,fun _ no => by cases no⟩

private theorem zero_instance_eq {s : Scheme} (closed : s.parameters = 0) {ty : MonoTy}
    (inst : s.Instance ty) : s.body.subst (Ground.zeroAssignment closed) = ty := by
  obtain ⟨_,x,_,_,eq⟩ := inst
  simpa only [Ground.zeroUnique closed x] using eq

namespace DeferredCase

private abbrev ClosedAnnotation := AnnotationTy (Fin 0)

private def atAnnotation {n : Nat} (choose : Fin n → ClosedAnnotation) : Assignment n :=
  fun p i => ((choose i).toTy p).subst (Ground.anyAssignment 0)

private theorem atAnnotation_mirrored {n : Nat} (choose : Fin n → ClosedAnnotation) (i : Fin n) :
    Mirrored (atAnnotation choose .producer i) (atAnnotation choose .demand i) :=
  Ground.closed_annotation_mirrored (choose i)

private theorem atAnnotation_coherent {n : Nat} (choose : Fin n → ClosedAnnotation) :
    Coherent (atAnnotation choose) := by
  intro i
  have h := atAnnotation_mirrored choose i
  exact ⟨h.2.1,h.1,fun t n q read => (h.2.2 t n q).mp read⟩

mutual
  private def closeAnnotation {n : Nat} (choose : Fin n → ClosedAnnotation) :
      AnnotationTy (Fin n) → ClosedAnnotation
    | .param i => choose i
    | .int => .int
    | .bool => .bool
    | .unit => .unit
    | .never => .never
    | .any => .any
    | .nominal f => .nominal f
    | .arrow d r => .arrow (closeAnnotation choose d) (closeAnnotation choose r)
    | .record fields => .record (closeFields choose fields)
    | .applied f args => .applied f (closeArgs choose args)
  termination_by structural a => a

  private def closeFields {n : Nat} (choose : Fin n → ClosedAnnotation) :
      List (Nat × AnnotationTy (Fin n)) → List (Nat × ClosedAnnotation)
    | [] => []
    | (label,a)::tail => (label,closeAnnotation choose a)::closeFields choose tail
  termination_by structural xs => xs

  private def closeArgs {n : Nat} (choose : Fin n → ClosedAnnotation) :
      List (Variance × AnnotationTy (Fin n)) → List (Variance × ClosedAnnotation)
    | [] => []
    | (mode,a)::tail => (mode,closeAnnotation choose a)::closeArgs choose tail
  termination_by structural xs => xs
end

/-- Closing a constructor payload is literal substitution of the
common annotation assignment at every formal occurrence. -/
theorem close_annotation_views {n : Nat} (choose : Fin n → ClosedAnnotation)
    (a : AnnotationTy (Fin n)) (p : Polarity) :
    ((closeAnnotation choose a).toTy p).subst (Ground.anyAssignment 0) =
      (a.toTy p).subst (atAnnotation choose) := by
  suffices ∀ q, ((closeAnnotation choose a).toTy q).subst (Ground.anyAssignment 0) =
      (a.toTy q).subst (atAnnotation choose) from this p
  apply AnnotationTy.rec
    (motive_1 := fun b => ∀ q, ((closeAnnotation choose b).toTy q).subst (Ground.anyAssignment 0) =
      (b.toTy q).subst (atAnnotation choose))
    (motive_2 := fun fs => ∀ p, fieldView (Ground.anyAssignment 0) p (closeFields choose fs) =
      fieldView (atAnnotation choose) p fs)
    (motive_3 := fun as => ∀ p, argView (Ground.anyAssignment 0) p (closeArgs choose as) =
      argView (atAnnotation choose) p as)
    (motive_4 := fun a => ∀ p, ((closeAnnotation choose a.2).toTy p).subst (Ground.anyAssignment 0) =
      (a.2.toTy p).subst (atAnnotation choose))
    (motive_5 := fun a => ∀ p, ((closeAnnotation choose a.2).toTy p).subst (Ground.anyAssignment 0) =
      (a.2.toTy p).subst (atAnnotation choose))
    (t := a)
  case arrow =>
    intro d r ihd ihr p
    change Ty.arrow
      (((closeAnnotation choose d).toTy p.flip).subst (Ground.anyAssignment 0))
      (((closeAnnotation choose r).toTy p).subst (Ground.anyAssignment 0)) = _
    rw [ihd,ihr]
    rfl
  case record =>
    intro fields ih p
    change Ty.record (fieldView (Ground.anyAssignment 0) p (closeFields choose fields)) =
      Ty.record (fieldView (atAnnotation choose) p fields)
    rw [ih]
  case applied =>
    intro f args ih p
    change Ty.tycon f (argView (Ground.anyAssignment 0) p (closeArgs choose args)) =
      Ty.tycon f (argView (atAnnotation choose) p args)
    rw [ih]
  case cons =>
    intro head tail hh ht p
    rcases head with ⟨k,a⟩
    change RecordTy.cons k
      (((closeAnnotation choose a).toTy p).subst (Ground.anyAssignment 0))
      (fieldView (Ground.anyAssignment 0) p (closeFields choose tail)) = _
    rw [hh,ht]
    rfl
  case cons =>
    intro head tail hh ht p
    rcases head with ⟨mode,a⟩
    cases mode with
    | covariant =>
      change TyArgs.cov (((closeAnnotation choose a).toTy p).subst (Ground.anyAssignment 0))
        (argView (Ground.anyAssignment 0) p (closeArgs choose tail)) = _
      rw [hh,ht]
      rfl
    | contravariant =>
      change TyArgs.contra (((closeAnnotation choose a).toTy p.flip).subst (Ground.anyAssignment 0))
        (argView (Ground.anyAssignment 0) p (closeArgs choose tail)) = _
      rw [hh,ht]
      rfl
    | invariant =>
      change TyArgs.inv (((closeAnnotation choose a).toTy .producer).subst (Ground.anyAssignment 0))
        (((closeAnnotation choose a).toTy .demand).subst (Ground.anyAssignment 0))
        (argView (Ground.anyAssignment 0) p (closeArgs choose tail)) = _
      rw [hh,hh,ht]
      rfl
    | unused =>
      change TyArgs.unused (argView (Ground.anyAssignment 0) p (closeArgs choose tail)) = _
      rw [ht]
      rfl
  all_goals first | (intros; rfl) | (intro _ _ ih; exact ih)

end DeferredCase




-- Equality is obtained by structural comparison of the frozen syntax.
-- In particular a broad interval cannot be mistaken for a point just
-- because it passes a polar overlap check.
deriving instance DecidableEq for Ty, TyArgs, RecordTy, Variance

private abbrev ClosedCaseTy := AnnotationTy (Fin 0)

private def pointSpine (p : Polarity) : List ClosedCaseTy → TyArgs Empty p
  | [] => .nil
  | a :: more => .inv (payloadType a) (negative (Ground.anyAssignment 0) a) (pointSpine p more)

private theorem pointSpine_modes (p : Polarity) (xs : List ClosedCaseTy) :
    (pointSpine p xs).modes = List.replicate xs.length .invariant := by
  induction xs with
  | nil => rfl
  | cons a more ih =>
    change .invariant :: (pointSpine p more).modes = .invariant :: List.replicate more.length .invariant
    rw [ih]

private structure RigidCase where
  family : Nat
  centres : List ClosedCaseTy
  someCentre : centres ≠ []

private def RigidCase.modes (c : RigidCase) : List Variance :=
  List.replicate c.centres.length .invariant

private def RigidCase.producer (c : RigidCase) : MonoTy :=
  .tycon c.family (pointSpine .producer c.centres)

private def RigidCase.pick (c : RigidCase) (decl : EnumDecl) (same : decl.modes = c.modes)
    (i : Fin decl.modes.length) : ClosedCaseTy :=
  c.centres.get (i.cast (by rw [same,RigidCase.modes,List.length_replicate]))

private def RigidCase.assign (c : RigidCase) (decl : EnumDecl) (same : decl.modes = c.modes) :
    Assignment decl.modes.length :=
  DeferredCase.atAnnotation (c.pick decl same)

private def RigidCase.close (c : RigidCase) (decl : EnumDecl) (same : decl.modes = c.modes)
    (a : AnnotationTy (Fin decl.modes.length)) : ClosedCaseTy :=
  DeferredCase.closeAnnotation (c.pick decl same) a

private def indexedSpine {n : Nat} (p : Polarity) (x : Assignment n) :
    List (Fin n) → TyArgs Empty p
  | [] => .nil
  | i :: rest => .inv (x .producer i) (x .demand i) (indexedSpine p x rest)

private theorem argView_indexedSpine {n : Nat} (p : Polarity) (x : Assignment n)
    (indices : List (Fin n)) :
    argView x p (indices.map (fun i => (.invariant,AnnotationTy.param i))) =
      indexedSpine p x indices := by
  induction indices with
  | nil => rfl
  | cons a tail ih =>
    change TyArgs.inv (x .producer a) (x .demand a)
      (argView x p (tail.map (fun i => (.invariant,AnnotationTy.param i)))) = _
    rw [ih]
    rfl

private theorem result_all_invariant (decl : EnumDecl)
    (all : ∀ i : Fin decl.modes.length, decl.modes.get i = .invariant)
    (x : Assignment decl.modes.length) (family : Nat) (p : Polarity) :
    ((decl.result family).toTy p).subst x = .tycon family (indexedSpine p x (List.finRange decl.modes.length)) := by
  change Ty.tycon family (argView x p (List.ofFn fun i => (decl.modes.get i,AnnotationTy.param i))) = _
  have parameters : (List.ofFn fun i : Fin decl.modes.length => (decl.modes.get i,AnnotationTy.param i)) =
      (List.finRange decl.modes.length).map (fun i => (.invariant,AnnotationTy.param i)) := by
    rw [List.finRange,List.map_ofFn]
    exact congrArg List.ofFn (funext fun i => congrArg (fun mode => (mode,AnnotationTy.param i)) (all i))
  rw [parameters,argView_indexedSpine]

private theorem result_indexedSpine (c : RigidCase) (decl : EnumDecl) (same : decl.modes = c.modes)
    (x : Assignment decl.modes.length) (family : Nat) (p : Polarity) :
    ((decl.result family).toTy p).subst x = .tycon family (indexedSpine p x (List.finRange decl.modes.length)) := by
  have all (i : Fin decl.modes.length) : decl.modes.get i = .invariant := by
    have member : decl.modes.get i ∈ c.modes :=
      Eq.mp (congrArg (fun modes => decl.modes.get i ∈ modes) same) (decl.modes.get_mem i)
    exact (List.mem_replicate.mp member).2
  exact result_all_invariant decl all x family p

private theorem indexedSpine_points (c : RigidCase) (decl : EnumDecl) (same : decl.modes = c.modes)
    (p : Polarity) (indices : List (Fin decl.modes.length)) :
    indexedSpine p (c.assign decl same) indices = pointSpine p (indices.map (c.pick decl same)) := by
  induction indices with
  | nil => rfl
  | cons i rest ih =>
    change TyArgs.inv _ _ (indexedSpine p (c.assign decl same) rest) = _
    rw [ih]
    rfl

private theorem picked_points (c : RigidCase) (decl : EnumDecl) (same : decl.modes = c.modes) :
    (List.finRange decl.modes.length).map (c.pick decl same) = c.centres := by
  have len : decl.modes.length = c.centres.length := by rw [same,RigidCase.modes,List.length_replicate]
  unfold List.finRange
  rw [List.map_ofFn]
  have eq : (List.ofFn (fun i : Fin decl.modes.length => c.centres.get (i.cast len))) =
      List.ofFn (fun i : Fin c.centres.length => c.centres.get i) := by
    rcases decl with ⟨modes,ctors⟩
    dsimp only at same len ⊢
    -- The dependent list returned by ofFn depends only on its length.
    have structural (a b : Nat) (h : a = b) (f : Fin b → ClosedCaseTy) :
        (List.ofFn fun i : Fin a => f (i.cast h)) = List.ofFn f := by cases h; rfl
    exact structural _ _ len _
  change (List.ofFn (fun i : Fin decl.modes.length => c.centres.get (i.cast len))) = c.centres
  rw [eq]
  simpa only [List.get_eq_getElem] using (List.ofFn_getElem (xs := c.centres))

private theorem rigid_result (c : RigidCase) (decl : EnumDecl) (same : decl.modes = c.modes)
    (family : Nat) (p : Polarity) :
    ((decl.result family).toTy p).subst (c.assign decl same) = .tycon family (pointSpine p c.centres) := by
  rw [result_indexedSpine c decl same,indexedSpine_points,picked_points]

private theorem rigid_payload_list (c : RigidCase) (decl : EnumDecl) (same : decl.modes = c.modes)
    (templates : List (AnnotationTy (Fin decl.modes.length))) :
    (templates.map (c.close decl same)).map payloadType =
      templates.map (fun a => (a.toTy .producer).subst (c.assign decl same)) := by
  induction templates with
  | nil => rfl
  | cons a rest ih =>
    simp only [List.map_cons]
    rw [ih]
    exact congrArg (· :: _) (DeferredCase.close_annotation_views (c.pick decl same) a .producer)

namespace Ground

/-- An actual point determines the observations of any coherent
centre required at that point. This is an observation equality at
every independent endpoint table, not a syntactic unification claim. -/
theorem point_anchor_iff (ambient : CastTable) (lo p : MonoTy) (hi d : Demand)
    (point : Mirrored lo hi) (coherence : ∀ t, Guarantees t d p)
    (as : TyArgs Empty .producer) (bs : TyArgs Empty .demand) :
    Applied.SlotTests ambient (.inv lo hi as) (.inv p d bs) ↔
    (∀ t n q, Probe.holdsAt t n p q ↔ Probe.holdsAt t n lo q) ∧
    (∀ t n q, Probe.holdsAt t n d q ↔ Probe.holdsAt t n hi q) ∧
    Applied.SlotTests ambient as bs := by
  rw [Applied.inv_iff]
  constructor
  · rintro ⟨up,down,tail⟩
    exact ⟨fun t n q => ⟨fun hp => up t n q (coherence t n q hp),
                         fun hl => down t n q ((point.2.2 t n q).mp hl)⟩,
      fun t n q => ⟨fun hd => (point.2.2 t n q).mp (up t n q hd),
                     fun hh => coherence t n q (down t n q hh)⟩,tail⟩
  · rintro ⟨passOut,passIn,tail⟩
    exact ⟨fun t n q hd => (point.2.2 t n q).mpr ((passIn t n q).mp hd),
      fun t n q hh => (passOut t n q).mpr ((point.2.2 t n q).mpr hh),tail⟩

end Ground

namespace DeferredCase

private def SameObservations {p : Polarity} (a b : Ty Empty p) : Prop :=
  ∀ table depth probe, Probe.holdsAt table depth a probe ↔ Probe.holdsAt table depth b probe

private def SameSlots {p : Polarity} (a b : TyArgs Empty p) : Prop :=
  a.modes = b.modes ∧ ∀ table depth index test, slotHolds table depth a index test ↔
    slotHolds table depth b index test

private def SameFields {p : Polarity} (a b : RecordTy Empty p) : Prop :=
  ∀ t n k q, Probe.holdsAt t n (.record a) (.field k q) ↔
    Probe.holdsAt t n (.record b) (.field k q)

private theorem sameObservations_arrow {p : Polarity}
    {d c : Ty Empty p.flip} {a b : Ty Empty p}
    (in_ : SameObservations d c) (out : SameObservations a b) :
    SameObservations (.arrow d a) (.arrow c b) := by
  intro t n probe
  cases probe <;> try (cases n <;> rfl)
  case call v q =>
    cases n with
    | zero =>
      exact and_congr_right (fun _ => out t 0 q)
    | succ k =>
      have guard : (∀ q, Probe.holdsAt CastTable.empty k d q → Probe.holdsAt t k v q) ↔
                (∀ q, Probe.holdsAt CastTable.empty k c q → Probe.holdsAt t k v q) :=
        ⟨fun h q x => h q ((in_ _ _ _).mpr x),fun h q x => h q ((in_ _ _ _).mp x)⟩
      exact and_congr guard (out t (k+1) q)

private theorem sameObservations_nominal {p : Polarity} {a b : TyArgs Empty p}
    (f : Nat) (same : SameSlots a b) :
    SameObservations (.tycon f a) (.tycon f b) := by
  intro t n probe
  cases probe with
  | applied g ms =>
    rw [Applied.appliedHead,Applied.appliedHead,same.1]
  | slot g k q =>
    rw [slotFamily,slotFamily,same.2]
  | _ =>
    by_cases left : a.modes = []
    · have right : b.modes = [] := same.1 ▸ left
      cases a <;> simp [TyArgs.modes] at left
      cases b <;> simp [TyArgs.modes] at right
      cases n <;> rfl
    · have right : b.modes ≠ [] := same.1 ▸ left
      cases a <;> cases b <;> try (simp [TyArgs.modes] at left right)
      all_goals cases n <;> rfl

private theorem sameSlots_cov {p : Polarity} {a b : Ty Empty p} {as bs : TyArgs Empty p}
    (head : SameObservations a b) (tail : SameSlots as bs) :
    SameSlots (.cov a as) (.cov b bs) := by
  refine ⟨congrArg (List.cons Variance.covariant) tail.1,?_⟩
  intro t n i q
  cases i with
  | zero =>
    cases q <;> try (cases n <;> rfl)
    rename_i probe
    exact (Applied.covZero t n a as probe).trans
      ((head t n probe).trans (Applied.covZero t n b bs probe).symm)
  | succ i =>
    exact ((succSlot t n as i q).1 a).trans ((tail.2 t n i q).trans ((succSlot t n bs i q).1 b).symm)

private theorem sameSlots_contra {p : Polarity} {a b : Ty Empty p.flip}
    {as bs : TyArgs Empty p} (head : SameObservations a b) (tail : SameSlots as bs) :
    SameSlots (.contra a as) (.contra b bs) := by
  refine ⟨congrArg (List.cons Variance.contravariant) tail.1,?_⟩
  intro t n i q
  cases i with
  | zero =>
    cases q <;> try (cases n <;> rfl)
    rename_i v
    cases n with
    | zero => rfl
    | succ k =>
      have guard : Applied.InputAt t k v a ↔ Applied.InputAt t k v b :=
        ⟨fun h q x => h q ((head _ _ _).mpr x),fun h q x => h q ((head _ _ _).mp x)⟩
      exact (Applied.contraZero (p := p) t k a as v).trans
        (guard.trans (Applied.contraZero (p := p) t k b bs v).symm)
  | succ i =>
    exact ((succSlot t n as i q).2.1 a).trans ((tail.2 t n i q).trans ((succSlot t n bs i q).2.1 b).symm)

private theorem sameSlots_inv {p : Polarity} {a c : MonoTy} {b d : Demand}
    {as bs : TyArgs Empty p}
    (lo : SameObservations a c) (hi : SameObservations b d) (tail : SameSlots as bs) :
    SameSlots (.inv a b as) (.inv c d bs) := by
  refine ⟨congrArg (List.cons Variance.invariant) tail.1,?_⟩
  intro t n i q
  cases i with
  | zero =>
    cases q with
    | lower tab probe =>
      cases p
      · have h := not_congr (hi tab n probe)
        cases n <;> simpa [slotHolds,Probe.holdsAt,Probe.step] using h
      · have h := not_congr (lo tab n probe)
        cases n <;> simpa [slotHolds,Probe.holdsAt,Probe.step] using h
    | upper tab probe =>
      cases p
      · have h := lo tab n probe
        cases n <;> simpa [slotHolds,Probe.holdsAt,Probe.step] using h
      · have h := hi tab n probe
        cases n <;> simpa [slotHolds,Probe.holdsAt,Probe.step] using h
    | _ => cases n <;> rfl
  | succ i =>
    exact ((succSlot t n as i q).2.2.1 a b).trans
      ((tail.2 t n i q).trans ((succSlot t n bs i q).2.2.1 c d).symm)

private theorem sameSlots_unused {p : Polarity} {as bs : TyArgs Empty p}
    (tail : SameSlots as bs) : SameSlots (.unused as) (.unused bs) := by
  refine ⟨congrArg (List.cons Variance.unused) tail.1,?_⟩
  intro t n i q
  cases i with
  | zero => cases n <;> cases q <;> rfl
  | succ i =>
    exact (succSlot t n as i q).2.2.2.trans ((tail.2 t n i q).trans (succSlot t n bs i q).2.2.2.symm)

/-- Pointwise agreement of formal-variable observations is preserved by
any written type, also in argument tests and under the independent
cast tables of a nested invariant slot. -/
theorem subst_preserves_observation_agreement {n : Nat} (left right : Assignment n)
    (agree : ∀ p i, SameObservations (left p i) (right p i))
    {p : Polarity} (ty : Ty (Fin n) p) :
    SameObservations (ty.subst left) (ty.subst right) := by
  induction ty using Ty.rec
    (motive_2 := fun _ args => SameSlots (args.subst left) (args.subst right))
    (motive_3 := fun _ fs => SameFields (fs.subst left) (fs.subst right))
  case param name => exact agree _ name
  case arrow d a id_ ia => exact sameObservations_arrow id_ ia
  case union a b ia ib =>
    intro t n q
    change Probe.holdsAt t n (.union (a.subst left) (b.subst left)) q ↔
      Probe.holdsAt t n (.union (a.subst right) (b.subst right)) q
    rw [Centers.union_observes,Centers.union_observes]
    exact and_congr (ia t n q) (ib t n q)
  case inter a b ia ib =>
    intro t n q
    change Probe.holdsAt t n (.inter (a.subst left) (b.subst left)) q ↔
      Probe.holdsAt t n (.inter (a.subst right) (b.subst right)) q
    rw [Centers.inter_observes,Centers.inter_observes]
    exact or_congr (ia t n q) (ib t n q)
  case tycon f args ih => exact sameObservations_nominal f ih
  case record fields ih =>
    intro t n q
    cases q <;> try (cases n <;> rfl)
    exact ih t n _ _
  case cov a tail ia it => exact sameSlots_cov ia it
  case contra a tail ia it => exact sameSlots_contra ia it
  case inv a b tail ia ib it => exact sameSlots_inv ia ib it
  case unused tail ih => exact sameSlots_unused ih
  case cons k field tail ih it =>
    intro t n label probe
    change Probe.holdsAt t n (.record (.cons k (field.subst left) (tail.subst left))) _ ↔
      Probe.holdsAt t n (.record (.cons k (field.subst right) (tail.subst right))) _
    rw [fieldAtCons,fieldAtCons]
    by_cases here : k = label
    · simpa only [ite_eq_left here] using ih t n probe
    · simpa only [ite_eq_right here] using it t n label probe
  case nil => exact ⟨rfl,fun _ _ _ _ => Iff.rfl⟩
  case nil => exact fun _ _ _ _ => Iff.rfl
  all_goals exact fun _ _ _ => Iff.rfl

end DeferredCase


private theorem invert_nominal_arm {env : Env} {head : Option Nat} {pat : Pattern}
    {body : Expr} {input output : MonoTy} {last : List (Pattern × Expr)}
    {fields : List (AnnotationTy (Fin 0))}
    (allow : armPayload env head pat = some fields)
    (typed : ArmsTyping env.enums (env.locals.map Binding.signature) input ((pat,body)::last) output) :
    Typing (payloadEnv env fields) body output ∧
      ArmsTyping env.enums (env.locals.map Binding.signature) input last output := by
  cases typed
  case cons bind hd tail =>
    rename_i locals
    have eq : locals = fields.map payloadType := by
      cases pat
      case wildcard =>
        have empty : fields = [] := Option.some.inj allow |>.symm
        rw [empty]
        exact bind
      case bind => contradiction
      case ctor family tag arity =>
        obtain ⟨_,ctors,de,atTag,_⟩ := selected_payloads env head family tag arity fields allow
        obtain ⟨decl,chosen,args,selected,_,x,_,_,payload,_⟩ := bind
        rw [de] at chosen
        cases chosen
        rw [atTag] at selected
        cases selected
        have same : x = Ground.anyAssignment 0 := by
          funext _ i
          exact Fin.elim0 i
        subst x
        exact payload
    rw [eq] at hd
    refine ⟨(typing_with_fixed_payloads env fields body output).mpr ?_,tail⟩
    simpa only [List.map_map,Function.comp_def] using hd

private def reopenGround {n : Nat} {p : Polarity} (t : Ty Empty p) : Ty (Fin n) p :=
  Application.rename Empty.elim t

private theorem reopenGround_subst {n : Nat} {p : Polarity} (t : Ty Empty p) (x : Assignment n) :
    (reopenGround t).subst x = t := by
  have id_sub (u : Ty Empty p) : u.subst (fun _ i => .param i) = u := by
    clear t x
    induction u using Ty.rec
      (motive_2 := fun _ a => a.subst (fun _ i => .param i) = a)
      (motive_3 := fun _ a => a.subst (fun _ i => .param i) = a)
    all_goals intros; simp_all only [Ty.subst,TyArgs.subst,RecordTy.subst]
  unfold reopenGround Application.rename
  rw [Application.subst_comp]
  have same : (fun q (i : Empty) => (Ty.param (p := q) (Empty.elim i : Fin n)).subst x) =
      (fun q (i : Empty) => Ty.param (p := q) i) := by
    funext q i
    exact Empty.elim i
  rw [same]
  exact id_sub t

private def anchorSource {n : Nat} (family : Nat) (a : ClosedCaseTy) : Ty (Fin n) .producer :=
  reopenGround (.tycon family (pointSpine .producer [a]))

private def anchorTarget {n : Nat} (family : Nat) (name : Fin n) : Ty (Fin n) .demand :=
  .tycon family (.inv (.param name) (.param name) .nil)

private def proposeAnchor {n : Nat} (t : Ty (Fin n) .producer) : Option (Nat × ClosedCaseTy) :=
  match t.subst (Ground.anyAssignment n) with
  | .tycon family (.inv lo _ .nil) => (Ground.readAnnotation lo).map (family,·)
  | _ => none

private def readAnchorRow {n : Nat} (name : Fin n) : Bound (Fin n) → Option ClosedCaseTy
  | .accepts source demand => do
    let candidate ← proposeAnchor source
    if source = anchorSource candidate.1 candidate.2 ∧ demand = anchorTarget candidate.1 name then
      some candidate.2
    else none
  | _ => none

private theorem readAnchorRow_sound {n : Nat} {name : Fin n} {row : Bound (Fin n)} {a : ClosedCaseTy}
    (got : readAnchorRow name row = some a) :
    ∃ family, row = .accepts (anchorSource family a) (anchorTarget family name) := by
  cases row <;> try contradiction
  case accepts src dst =>
    obtain ⟨⟨f,choice⟩,_,h⟩ := Option.bind_eq_some_iff.mp got
    split at h
    · rename_i exactRows
      cases Option.some.inj h
      exact ⟨f,by rw [exactRows.1,exactRows.2]⟩
    · contradiction

private def readNamedSlot {n : Nat} (rows : List (Bound (Fin n))) :
    Ty (Fin n) .producer → Ty (Fin n) .demand → Option ClosedCaseTy
  | .param i, .param j => if i = j then rows.findSome? (readAnchorRow i) else none
  | _, _ => none

private def readGroundSlot {n : Nat} (lo : Ty (Fin n) .producer) (hi : Ty (Fin n) .demand) :
    Option ClosedCaseTy := do
  let a ← Ground.readAnnotation (lo.subst (Ground.anyAssignment n))
  if lo = reopenGround (payloadType a) ∧ hi = reopenGround (negative (Ground.anyAssignment 0) a) then
    some a
  else none

private def readSlot {n : Nat} (rows : List (Bound (Fin n))) (lo : Ty (Fin n) .producer)
    (hi : Ty (Fin n) .demand) : Option ClosedCaseTy :=
  (readNamedSlot rows lo hi).orElse (fun _ => readGroundSlot lo hi)

private def readSlots {n : Nat} {p : Polarity} (rows : List (Bound (Fin n))) :
    TyArgs (Fin n) p → Option (List ClosedCaseTy)
  | .nil => some []
  | .inv lo hi tail => do
    let a ← readSlot rows lo hi
    let more ← readSlots rows tail
    some (a :: more)
  | _ => none
termination_by structural args => args

private theorem find_anchor_observations {n : Nat} (rows : List (Bound (Fin n))) (x : Assignment n)
    (coh : Coherent x) (holds : ∀ b ∈ rows, Centers.Holds x b)
    (name : Fin n) (a : ClosedCaseTy) (read : rows.findSome? (readAnchorRow name) = some a) :
    DeferredCase.SameObservations (x .producer name) (payloadType a) ∧
      DeferredCase.SameObservations (x .demand name) (negative (Ground.anyAssignment 0) a) := by
  obtain ⟨prior,row,later,parts,found,_⟩ := List.findSome?_eq_some_iff.mp read
  have mem : row ∈ rows := by
    rw [parts]
    exact List.mem_append.mpr (.inr (.head _))
  obtain ⟨family,exactRow⟩ := readAnchorRow_sound found
  rw [exactRow] at mem
  have actual := holds _ mem
  change Accepts CastTable.empty ((anchorSource family a).subst x) ((anchorTarget family name).subst x) at actual
  unfold anchorSource at actual
  rw [reopenGround_subst] at actual
  change Accepts CastTable.empty
    (.tycon family (.inv (payloadType a) (negative (Ground.anyAssignment 0) a) .nil))
    (.tycon family (.inv (x .producer name) (x .demand name) .nil)) at actual
  have checks := (Applied.accepts_iff CastTable.empty family family _ _ (by simp [TyArgs.modes])).mp actual
  have mir := Ground.closed_annotation_mirrored a
  have point := (Ground.point_anchor_iff CastTable.empty _ _ _ _ mir (coh name).2.2 .nil .nil).mp
    checks.2.2.2.2
  exact ⟨point.1,point.2.1⟩

private theorem readNamedSlot_observations {n : Nat} (rows : List (Bound (Fin n))) (x : Assignment n)
    (coh : Coherent x) (holds : ∀ b ∈ rows, Centers.Holds x b) (lo : Ty (Fin n) .producer) (hi : Ty (Fin n) .demand)
    (a : ClosedCaseTy) (got : readNamedSlot rows lo hi = some a) :
    DeferredCase.SameObservations (lo.subst x) (payloadType a) ∧
      DeferredCase.SameObservations (hi.subst x) (negative (Ground.anyAssignment 0) a) := by
  cases lo <;> try contradiction
  case param i =>
    cases hi <;> try contradiction
    case param j =>
      change (if i = j then rows.findSome? (readAnchorRow i) else none) = some a at got
      split at got
      · rename_i same
        subst j
        exact find_anchor_observations rows x coh holds i a got
      · contradiction

private theorem readGroundSlot_eq {n : Nat} (x : Assignment n)
    (lo : Ty (Fin n) .producer) (hi : Ty (Fin n) .demand)
    (a : ClosedCaseTy) (got : readGroundSlot lo hi = some a) :
    lo.subst x = payloadType a ∧ hi.subst x = negative (Ground.anyAssignment 0) a := by
  obtain ⟨chosen,_,h⟩ := Option.bind_eq_some_iff.mp got
  split at h
  · rename_i stored
    cases Option.some.inj h
    rw [stored.1,stored.2,reopenGround_subst,reopenGround_subst]
    exact ⟨rfl,rfl⟩
  · contradiction

private theorem readSlot_observations {n : Nat} (rows : List (Bound (Fin n))) (x : Assignment n)
    (coh : Coherent x) (holds : ∀ b ∈ rows, Centers.Holds x b) (lo : Ty (Fin n) .producer) (hi : Ty (Fin n) .demand)
    (a : ClosedCaseTy) (got : readSlot rows lo hi = some a) :
    DeferredCase.SameObservations (lo.subst x) (payloadType a) ∧
      DeferredCase.SameObservations (hi.subst x) (negative (Ground.anyAssignment 0) a) := by
  cases h : readNamedSlot rows lo hi with
  | none =>
    have two := readGroundSlot_eq x lo hi a (by simpa [readSlot,h] using got)
    rw [two.1,two.2]
    exact ⟨fun _ _ _ => Iff.rfl,fun _ _ _ => Iff.rfl⟩
  | some chosen =>
    have eq : chosen = a := by simpa [readSlot,h] using got
    subst chosen
    exact readNamedSlot_observations rows x coh holds lo hi a h

private theorem readSlots_preserves {n : Nat} (rows : List (Bound (Fin n))) (x : Assignment n)
    (coh : Coherent x) (holds : ∀ b ∈ rows, Centers.Holds x b) {p : Polarity}
    (args : TyArgs (Fin n) p) {points : List ClosedCaseTy}
    (got : readSlots rows args = some points) :
    DeferredCase.SameSlots (args.subst x) (pointSpine p points) ∧ (pointSpine p points).Valid := by
  induction args using TyArgs.rec
    (motive_1 := fun _ _ => True) (motive_3 := fun _ _ => True) generalizing points
  all_goals try (exact True.intro)
  all_goals try contradiction
  case nil =>
    cases Option.some.inj got
    exact ⟨⟨rfl,fun _ _ _ _ => Iff.rfl⟩,trivial⟩
  case inv left right tail _ _ ih =>
    obtain ⟨a,read,h⟩ := Option.bind_eq_some_iff.mp got
    obtain ⟨rest,readRest,eq⟩ := Option.bind_eq_some_iff.mp h
    cases Option.some.inj eq
    obtain ⟨lo,hi⟩ := readSlot_observations rows x coh holds left right a read
    obtain ⟨remaining,valid⟩ := ih readRest
    have mir := Ground.closed_annotation_mirrored a
    refine ⟨DeferredCase.sameSlots_inv lo hi remaining,?_⟩
    exact ⟨mir.1,mir.2.1,fun tab m q h => (mir.2.2 tab m q).mpr h,valid⟩

private def readKnownCase (s : Scheme) : Option RigidCase :=
  match s.body with
  | .tycon family args => do
    let points ← readSlots s.bounds args
    if hasPoint : points ≠ [] then some ⟨family,points,hasPoint⟩ else none
  | _ => none

private theorem readKnownCase_shape {s : Scheme} {c : RigidCase} (got : readKnownCase s = some c) :
    ∃ args, s.body = .tycon c.family args ∧ readSlots s.bounds args = some c.centres := by
  unfold readKnownCase at got
  split at got
  next family args raw =>
    obtain ⟨points,read,chosen⟩ := Option.bind_eq_some_iff.mp got
    split at chosen
    · cases Option.some.inj chosen
      exact ⟨args,raw,read⟩
    · contradiction
  next => contradiction

private theorem readKnownCase_subtypes {s : Scheme} {c : RigidCase} {t : MonoTy}
    (got : readKnownCase s = some c) (inst : s.Instance t) :
    Subtype t c.producer ∧ Subtype c.producer t := by
  obtain ⟨args,body,read⟩ := readKnownCase_shape got
  obtain ⟨valid,x,coh,rows,returned⟩ := inst
  have holds : ∀ b ∈ s.bounds, Centers.Holds x b := by
    intro b mem
    cases b <;> exact rows _ mem
  have ⟨same,well⟩ := readSlots_preserves s.bounds x coh holds args read
  rw [body] at returned
  change Ty.tycon c.family (args.subst x) = t at returned
  subst t
  have obs := DeferredCase.sameObservations_nominal c.family same
  have knownValid : c.producer.Valid := well
  exact ⟨⟨valid,knownValid,fun tab _ h => ⟨valid,h.2.1,fun n q w => (obs tab n q).mpr (h.2.2 n q w)⟩⟩,
    ⟨knownValid,valid,fun tab _ h => ⟨knownValid,h.2.1,fun n q w => (obs tab n q).mp (h.2.2 n q w)⟩⟩⟩

private inductive CasePlan
  | ordinary (head : Option Nat)
  | invariant (known : RigidCase)

private def chooseCasePlan (s : Scheme) (arms : List (Pattern × Expr)) : CasePlan :=
  match readKnownCase s with
  | some known => .invariant known
  | none => .ordinary (chooseCaseHead s arms)

private def CasePlan.family : CasePlan → Option Nat
  | .ordinary head => head
  | .invariant known => some known.family

private def CasePlan.modes : CasePlan → List Variance
  | .ordinary _ => []
  | .invariant known => known.modes

private def SoundCaseInput (plan : CasePlan) (input : MonoTy) : Prop :=
  match plan with
  | .ordinary head => HeadAgrees head input
  | .invariant known => input = known.producer

private def PrincipalCaseInput (plan : CasePlan) (input : MonoTy) : Prop :=
  match plan with
  | .ordinary _ => True
  | .invariant known => Subtype known.producer input

private theorem choose_plan_input {s : Scheme} {t : MonoTy} (inst : s.Instance t)
    (arms : List (Pattern × Expr)) :
    ∃ input, Subtype t input ∧ SoundCaseInput (chooseCasePlan s arms) input := by
  cases h : readKnownCase s with
  | none => simpa [chooseCasePlan,h,SoundCaseInput] using choose_case_input inst arms
  | some known =>
    have both := readKnownCase_subtypes h inst
    exact ⟨known.producer,both.1,by simp [chooseCasePlan,h,SoundCaseInput]⟩

private theorem same_case_parameter {s : Scheme} {t target : MonoTy}
    (inst : s.Instance t) (arms : List (Pattern × Expr)) (sub : Subtype t target) :
    PrincipalCaseInput (chooseCasePlan s arms) target := by
  cases h : readKnownCase s with
  | none => simp [chooseCasePlan,h,PrincipalCaseInput]
  | some c =>
    have both := readKnownCase_subtypes h inst
    simpa [chooseCasePlan,h,PrincipalCaseInput] using subTrans both.2 sub

private theorem plan_family_shape {plan : CasePlan} {input : MonoTy}
    (agree : SoundCaseInput plan input) (family : Nat) (found : plan.family = some family) :
    ∃ args, input = .tycon family args ∧ args.modes = plan.modes := by
  cases plan with
  | ordinary head =>
    exact ⟨.nil,agree family found,rfl⟩
  | invariant known =>
    have eq : known.family = family := Option.some.inj found
    rw [agree]
    exact ⟨_,congrArg (fun f => Ty.tycon (p := .producer) f _) eq,pointSpine_modes _ _⟩

private def casePlanCovered (env : Env) (plan : CasePlan) (arms : List (Pattern × Expr)) : Bool :=
  arms.any (fun (pat,_) => wildcardArm pat) ||
    match plan.family with
    | none => false
    | some family =>
      match env.enums[family]? with
      | none => false
      | some decl => decide (decl.modes = plan.modes) && (List.range decl.constructors.length).all
          (fun tag => arms.any fun (pat,_) => matchesArmTag family tag pat)

private def rigidFields (env : Env) (known : RigidCase) (family tag arity : Nat) :
    Option (List ClosedCaseTy) :=
  if family = known.family then do
    let decl ← env.enums[family]?
    if same : decl.modes = known.modes then do
      let fields ← decl.constructors[tag]?
      if fields.length = arity then some (fields.map (known.close decl same)) else none
    else none
  else none

private theorem rigidFields_declaration (env : Env) (known : RigidCase) (family tag arity : Nat)
    (fields : List ClosedCaseTy) (ok : rigidFields env known family tag arity = some fields) :
    family = known.family ∧ ∃ decl, env.enums[family]? = some decl ∧
      ∃ (same : decl.modes = known.modes) (templates : List (AnnotationTy (Fin decl.modes.length))),
        decl.constructors[tag]? = some templates ∧ templates.length = arity ∧
          fields = templates.map (known.close decl same) := by
  unfold rigidFields at ok
  split at ok
  · rename_i f
    obtain ⟨decl,look,chosen⟩ := Option.bind_eq_some_iff.mp ok
    split at chosen
    · rename_i same
      obtain ⟨templates,atTag,keep⟩ := Option.bind_eq_some_iff.mp chosen
      split at keep
      · rename_i len
        exact ⟨f,decl,look,same,templates,atTag,len,(Option.some.inj keep).symm⟩
      · contradiction
    · contradiction
  · contradiction

private def planPayload (env : Env) (plan : CasePlan) (p : Pattern) :
    Option (List ClosedCaseTy) :=
  match plan with
  | .ordinary head => armPayload env head p
  | .invariant known =>
    match p with
    | .wildcard => some []
    | .bind => none
    | .ctor family tag arity => rigidFields env known family tag arity

private theorem case_from_coverage {env : Env} {source : Expr} {input output : MonoTy}
    {plan : CasePlan} {arms : List (Pattern × Expr)}
    (sourceOK : Typing env source input) (agrees : SoundCaseInput plan input)
    (nonempty : arms ≠ []) (cover : casePlanCovered env plan arms = true)
    (typed : ArmsTyping env.enums (env.locals.map Binding.signature) input arms output) :
    Typing env (.caseE source arms) output := by
  refine LocalTyping.caseE sourceOK nonempty ?_ typed
  rcases Bool.or_eq_true_iff.mp cover with wild | tags
  · obtain ⟨⟨p,e⟩,member,seen⟩ := List.any_eq_true.mp wild
    refine .inl ⟨(p,e),member,?_⟩
    cases p <;> first | rfl | contradiction
  · cases h : plan.family with
    | none => simp [h] at tags
    | some family =>
      cases declAt : env.enums[family]? with
      | none => simp [h,declAt] at tags
      | some decl =>
        have rules : decide (decl.modes = plan.modes) = true ∧
            (List.range decl.constructors.length).all
              (fun tag => arms.any fun (pat,_) => matchesArmTag family tag pat) = true := by
          simpa [h,declAt] using tags
        have noModes : decl.modes = plan.modes := of_decide_eq_true rules.1
        obtain ⟨args,same,shape⟩ := plan_family_shape agrees family h
        refine .inr ⟨family,decl,args,same,declAt,shape.trans noModes.symm,?_⟩
        intro tag within
        obtain ⟨⟨p,e⟩,member,seen⟩ :=
          List.any_eq_true.mp (List.all_eq_true.mp rules.2 tag (List.mem_range.mpr within))
        refine ⟨(p,e),member,?_⟩
        cases p
        case ctor f i ar =>
          have check : ((f == family) && (i == tag)) = true := seen
          have ⟨sameF,sameTag⟩ := Bool.and_eq_true_iff.mp check
          have eqF : f = family := beq_iff_eq.mp sameF
          have eqTag : i = tag := beq_iff_eq.mp sameTag
          subst f
          subst i
          change ((family == family) && (tag == tag)) = true
          simp
        all_goals contradiction

namespace Ground

/-- Directed reachability, independent of the worklist and of any type
assignment. The length of a walk is not part of the judgment. -/
inductive Reaches {n : Nat} (next : Fin n → List (Fin n)) (source : Fin n) : Fin n → Prop
  | self : Reaches next source source
  | step {u v : Fin n} : Reaches next source u → v ∈ next u → Reaches next source v

private theorem remainingEdges_erase {n : Nat} (next : Fin n → List (Fin n))
    (unseen : List (Fin n)) (i : Fin n) (visit : i ∈ unseen) :
    remainingEdges next unseen = (next i).length + remainingEdges next (unseen.erase i) := by
  induction unseen with
  | nil => contradiction
  | cons k tail ih =>
    by_cases same : k = i
    · subst k
      rw [List.erase_cons_head]
      rfl
    · have inside : i ∈ tail := (List.mem_cons.mp visit).resolve_left (Ne.symm same)
      have eq : (k :: tail).erase i = k :: tail.erase i := by simp [same]
      rw [eq]
      simp only [remainingEdges]
      have cost := ih inside
      omega

private theorem remainder_spec {n : Nat} (next : Fin n → List (Fin n))
    (fuel : Nat) (unseen todo : List (Fin n)) (nodup : unseen.Nodup)
    (adequate : flowBudget next unseen todo ≤ fuel) :
    let rest := remainderFuel next fuel unseen todo
    (∀ u ∈ rest, u ∈ unseen) ∧
    (∀ u ∈ todo, u ∉ rest) ∧
    (∀ u ∈ unseen, u ∉ rest → ∀ v ∈ next u, v ∉ rest) ∧
    (∀ P : Fin n → Prop, (∀ u ∈ todo, P u) →
      (∀ u v, P u → v ∈ next u → P v) → ∀ u ∈ unseen, u ∉ rest → P u) := by
  induction fuel generalizing unseen todo with
  | zero =>
    simp [flowBudget] at adequate
  | succ fuel ih =>
    dsimp only
    cases todo with
    | nil =>
      change (∀ u ∈ unseen, u ∈ unseen) ∧ (∀ u ∈ ([] : List (Fin n)), u ∉ unseen) ∧ _
      exact ⟨fun _ h => h,(fun _ h => nomatch h),
        (fun _ h absent _ _ => False.elim (absent h)),
        (fun _ _ _ _ h absent => False.elim (absent h))⟩
    | cons first tail =>
      by_cases fresh : first ∈ unseen
      · simp only [remainderFuel,hasName_iff,ite_eq_left fresh,eraseName_eq]
        have enough : flowBudget next (unseen.erase first) (next first ++ tail) ≤ fuel := by
          have count := remainingEdges_erase next unseen first fresh
          simp only [flowBudget,List.length_cons,List.length_append] at adequate ⊢
          omega
        obtain ⟨sub,done,closed,sound⟩ :=
          ih (unseen.erase first) (next first ++ tail) (nodup.erase first) enough
        refine ⟨(fun u m => List.mem_of_mem_erase (sub u m)),?_,?_,?_⟩
        · intro u h
          rcases List.mem_cons.mp h with rfl | inTail
          · exact fun again => nodup.not_mem_erase (sub _ again)
          · exact done u (List.mem_append_right _ inTail)
        · intro u hu absent v hv
          by_cases same : u = first
          · subst u
            exact done v (List.mem_append_left _ hv)
          · exact closed u ((List.mem_erase_of_ne same).mpr hu) absent v hv
        · intro P work step u hu absent
          have base := work first List.mem_cons_self
          by_cases same : u = first
          · exact same ▸ base
          · refine sound P ?_ step u ((List.mem_erase_of_ne same).mpr hu) absent
            intro v member
            rcases List.mem_append.mp member with near | far
            · exact step first v base near
            · exact work v (List.mem_cons_of_mem _ far)
      · simp only [remainderFuel,hasName_iff,ite_eq_right fresh]
        have enough : flowBudget next unseen tail ≤ fuel := by
          simp only [flowBudget,List.length_cons] at adequate ⊢
          omega
        obtain ⟨sub,done,closed,sound⟩ := ih unseen tail nodup enough
        refine ⟨sub,?_,closed,?_⟩
        · intro u h
          rcases List.mem_cons.mp h with rfl | inTail
          · exact fun again => fresh (sub _ again)
          · exact done u inTail
        · exact fun P work step u hu absent =>
            sound P (fun v mem => work v (List.mem_cons_of_mem _ mem)) step u hu absent

theorem remainder_exact {n : Nat} (next : Fin n → List (Fin n)) (u v : Fin n) :
    v ∉ remainder next (List.finRange n) [u] ↔ Reaches next u v := by
  unfold remainder
  obtain ⟨_,seed,step,sound⟩ := remainder_spec next _ (List.finRange n) [u]
    (List.nodup_finRange n) (Nat.le_refl _)
  constructor
  · exact sound (Reaches next u)
      (fun j hj => by simp only [List.mem_singleton] at hj; subst j; exact .self)
      (fun _ _ havePath edge => .step havePath edge) v (List.mem_finRange v)
  · intro path
    induction path with
    | self => exact seed u (by simp)
    | @step src dst _ edge ih => exact step src (List.mem_finRange src) ih dst edge

private theorem bare_edge_membership {n : Nat} (rows : List (Bound (Fin n))) (u v : Fin n) :
    v ∈ successors (bareEdges rows) u ↔ (.accepts (.param u) (.param v)) ∈ rows := by
  constructor
  · intro h
    obtain ⟨⟨a,b⟩,ab,chosen⟩ := List.mem_filterMap.mp h
    change (if a = u then some b else none) = some v at chosen
    by_cases same : a = u
    · subst a
      have eq : b = v := by simpa using chosen
      subst b
      obtain ⟨r,hr,hit⟩ := List.mem_filterMap.mp ab
      cases r <;> try contradiction
      case accepts p d =>
        cases p <;> cases d <;> try contradiction
        case param.param np nd =>
          have pair : (np,nd) = (u,v) := Option.some.inj hit
          rw [(Prod.mk.inj pair).1,(Prod.mk.inj pair).2] at hr
          exact hr
    · simp [same] at chosen
  · intro seen
    apply List.mem_filterMap.mpr
    exact ⟨(u,v),(List.mem_filterMap.mpr ⟨_,seen,rfl⟩),by simp⟩

/-- Upper demands flow back along bare-name edges. This follows from
the packet's actual semantics at every cast table, not from identifying
both variable occurrences or from an arbitrary search limit. -/
theorem reachable_upper_transfer {n : Nat} (rows : List (Bound (Fin n)))
    (x : Assignment n) (good : Coherent x)
    (satisfies : ∀ r ∈ rows, Centers.Holds x r) (u v : Fin n)
    (path : Reaches (successors (bareEdges rows)) u v) (upper : Demand)
    (fromEnd : ∀ t, Guarantees t (x .producer v) upper) :
    ∀ t, Guarantees t (x .producer u) upper := by
  have related : ∀ j, Reaches (successors (bareEdges rows)) u j →
      ∀ t, Guarantees t (x .producer u) (x .producer j) := by
    intro j reach
    induction reach with
    | self => exact fun _ _ _ h => h
    | @step i j _ edge ih =>
      have row := satisfies (.accepts (.param i) (.param j)) ((bare_edge_membership rows i j).mp edge)
      change Accepts CastTable.empty (x .producer i) (x .demand j) at row
      intro t depth q need
      exact ih t depth q ((closed_polar_all_iff _ _).mp row.2.2 t depth q
        ((good j).2.2 t depth q need))
  exact fun t depth q need => related v path t depth q (fromEnd t depth q need)

#print axioms remainder_exact
#print axioms reachable_upper_transfer

end Ground

namespace Ground

private def UpperUnion (left right merged : ClosedAnn) : Prop :=
  ∀ t n q, Probe.holdsAt t n (compiledNegative merged) q ↔
    Probe.holdsAt t n (compiledNegative left) q ∨
    Probe.holdsAt t n (compiledNegative right) q

private theorem sameEmpty_views {a b : ClosedAnn} (eq : sameEmpty a b = true) :
    ∀ t n q, Probe.holdsAt t n (compiledNegative a) q ↔
      Probe.holdsAt t n (compiledNegative b) q := by
  obtain ⟨ab,ba⟩ := Bool.and_eq_true_iff.mp eq
  have ma := closed_annotation_mirrored a
  have mb := closed_annotation_mirrored b
  intro t n q
  exact ⟨fun ha => (mb.2.2 t n q).mp
    ((guarantees_all_iff _ _).mp ba t n q ha),
    fun hb => (ma.2.2 t n q).mp ((guarantees_all_iff _ _).mp ab t n q hb)⟩

private theorem sameEmpty_positive {a b : ClosedAnn} (eq : sameEmpty a b = true) :
    ∀ t n q, Probe.holdsAt t n (compiledPositive a) q ↔
      Probe.holdsAt t n (compiledPositive b) q := by
  intro t n q
  exact ((closed_annotation_mirrored a).2.2 t n q).trans
    ((sameEmpty_views eq t n q).trans ((closed_annotation_mirrored b).2.2 t n q).symm)

private theorem stronger_negative {a b : ClosedAnn} (h : stronger a b = true) :
    ∀ t, Guarantees t (compiledNegative a) (compiledNegative b) :=
  fun t n q seen => ((closed_annotation_mirrored a).2.2 t n q).mp
    ((guarantees_all_iff _ _).mp h t n q seen)

private theorem upper_stronger_left {l r : ClosedAnn} (h : stronger l r = true) :
    UpperUnion l r l :=
  fun t n q => ⟨Or.inl,fun p => p.elim id (stronger_negative h t n q)⟩

private theorem upper_stronger_right {l r : ClosedAnn} (h : stronger r l = true) :
    UpperUnion l r r :=
  fun t n q => ⟨Or.inr,fun p => p.elim (stronger_negative h t n q) id⟩

private theorem upper_arrow {a b l r m : ClosedAnn}
    (equalInput : sameEmpty a b = true) (result : UpperUnion l r m) :
    UpperUnion (.arrow a l) (.arrow b r) (.arrow a m) := by
  intro t n q
  change Probe.holdsAt t n (.arrow (p := .demand) (compiledPositive a) (compiledNegative m)) q ↔
    Probe.holdsAt t n (.arrow (p := .demand) (compiledPositive a) (compiledNegative l)) q ∨
    Probe.holdsAt t n (.arrow (p := .demand) (compiledPositive b) (compiledNegative r)) q
  cases q
  case call v probe =>
    cases n with
    | zero =>
      change (True ∧ Probe.holdsAt t 0 (compiledNegative m) probe) ↔
        (True ∧ Probe.holdsAt t 0 (compiledNegative l) probe) ∨
        (True ∧ Probe.holdsAt t 0 (compiledNegative r) probe)
      simpa only [true_and] using result t 0 probe
    | succ k =>
      let L := ∀ q, Probe.holdsAt CastTable.empty k (compiledPositive a) q → Probe.holdsAt t k v q
      let R := ∀ q, Probe.holdsAt CastTable.empty k (compiledPositive b) q → Probe.holdsAt t k v q
      change (L ∧ Probe.holdsAt t (k+1) (compiledNegative m) probe) ↔
        (L ∧ Probe.holdsAt t (k+1) (compiledNegative l) probe) ∨
        (R ∧ Probe.holdsAt t (k+1) (compiledNegative r) probe)
      have eq : L ↔ R := ⟨fun h q hb => h q ((sameEmpty_positive equalInput _ _ _).mpr hb),
        fun h q ha => h q ((sameEmpty_positive equalInput _ _ _).mp ha)⟩
      rw [← eq, result]
      exact and_or_left
  all_goals cases n <;> simp [Probe.holdsAt,Probe.step]

private theorem find_erased (fields : AnnFields) (erased key : Nat) :
    annField key (eraseField erased fields) = if erased = key then none else annField key fields := by
  induction fields with
  | nil => simp [eraseField,annField]
  | cons head tail ih =>
    obtain ⟨label,a⟩ := head
    by_cases h : label = erased
    · subst label
      by_cases same : erased = key
      · simpa [eraseField,annField,same] using ih
      · simpa [eraseField,annField,same] using ih
    · by_cases e : label = key
      · subst label
        have different : erased ≠ key := Ne.symm h
        simp [eraseField,annField,h,different]
      · by_cases same : erased = key
        · subst erased
          simpa [eraseField,annField,e] using ih
        · simpa [eraseField,annField,h,e,same] using ih

private def OptionObservation (t : CastTable) (n : Nat) (q : Probe) : Option ClosedAnn → Prop
  | none => False
  | some a => Probe.holdsAt t n (compiledNegative a) q

private theorem fuseFields_exact (fuse : ClosedAnn → ClosedAnn → Option ClosedAnn)
    (sub : ∀ a b m, fuse a b = some m → UpperUnion a b m)
    (l r m : AnnFields) (success : fuseFields fuse l r = some m)
    (t : CastTable) (n : Nat) (key : Nat) (q : Probe) :
    OptionObservation t n q (annField key m) ↔
      OptionObservation t n q (annField key l) ∨ OptionObservation t n q (annField key r) := by
  induction l generalizing r m with
  | nil =>
    have eq : r = m := Option.some.inj success
    subst m
    simp [annField,OptionObservation]
  | cons front tail ih =>
    obtain ⟨label,a⟩ := front
    cases found : annField label r with
    | none =>
      simp only [fuseFields,found] at success
      cases next : fuseFields fuse tail r with
      | none => simp [next] at success
      | some ms =>
        have eq : (label,a) :: ms = m := by simpa [next] using success
        subst m
        by_cases here : label = key
        · subst key
          simp [annField,OptionObservation,found]
        · simpa [annField,here] using ih r ms next
    | some b =>
      simp only [fuseFields,found] at success
      cases joint : fuse a b with
      | none => simp [joint] at success
      | some c =>
        cases next : fuseFields fuse tail (eraseField label r) with
        | none => simp [joint,next] at success
        | some ms =>
          have eq : (label,c) :: ms = m := by simpa [joint,next] using success
          subst m
          by_cases here : label = key
          · subst key
            simpa [annField,found,OptionObservation] using sub a b c joint t n q
          · simpa only [annField,ite_eq_right here,find_erased] using ih (eraseField label r) ms next

private theorem compiled_field (fields : AnnFields) (key : Nat) :
    fieldAt (fieldView (anyAssignment 0) .demand fields) key =
      (annField key fields).map compiledNegative := by
  induction fields with
  | nil => rfl
  | cons head tail ih =>
    obtain ⟨k,a⟩ := head
    change (if k = key then some (compiledNegative a)
      else fieldAt (fieldView (anyAssignment 0) .demand tail) key) =
      (if k = key then some a else annField key tail).map compiledNegative
    rw [ih]
    split <;> rfl

private theorem compiled_observation (t : CastTable) (n : Nat) (key : Nat) (q : Probe)
    (fields : AnnFields) :
    Probe.holdsAt t n (compiledNegative (.record fields)) (.field key q) ↔
      OptionObservation t n q (annField key fields) := by
  change Probe.holdsAt t n (.record (fieldView (anyAssignment 0) .demand fields)) _ ↔ _
  rw [readField,compiled_field]
  cases annField key fields <;> simp [OptionObservation]

private theorem upper_record (fuse : ClosedAnn → ClosedAnn → Option ClosedAnn)
    (sub : ∀ a b m, fuse a b = some m → UpperUnion a b m)
    (l r m : AnnFields) (success : fuseFields fuse l r = some m) :
    UpperUnion (.record l) (.record r) (.record m) := by
  intro t n q
  cases q
  case field key test =>
    simp only [compiled_observation]
    exact fuseFields_exact fuse sub l r m success t n key test
  all_goals
    change Probe.holdsAt t n (.record (fieldView (anyAssignment 0) .demand m)) _ ↔
      Probe.holdsAt t n (.record (fieldView (anyAssignment 0) .demand l)) _ ∨
      Probe.holdsAt t n (.record (fieldView (anyAssignment 0) .demand r)) _
    cases n <;> simp [Probe.holdsAt,Probe.step]

private theorem fuseUpper_exact (fuel : Nat) (l r out : ClosedAnn)
    (success : fuseUpper fuel l r = some out) : UpperUnion l r out := by
  induction fuel generalizing l r out with
  | zero => simp [fuseUpper] at success
  | succ fuel ih =>
    by_cases hL : stronger l r = true
    · have got : l = out := by simpa [fuseUpper,hL] using success
      subst out
      exact upper_stronger_left hL
    by_cases hR : stronger r l = true
    · have got : r = out := by simpa [fuseUpper,hL,hR] using success
      subst out
      exact upper_stronger_right hR
    simp only [fuseUpper,ite_eq_right hL,ite_eq_right hR] at success
    cases l <;> cases r <;> try contradiction
    case record.record l r =>
      cases merge : fuseFields (fuseUpper fuel) l r with
      | none => simp [merge] at success
      | some fields =>
        cases (show AnnotationTy.record fields = out by simpa [merge] using success)
        exact upper_record _ ih l r fields merge
    case arrow.arrow a l b r =>
      change (if sameEmpty a b = true then (fuseUpper fuel l r).map (.arrow a)
        else none) = some out at success
      by_cases eq : sameEmpty a b = true
      · cases merge : fuseUpper fuel l r with
        | none => simp [eq,merge] at success
        | some merged =>
          cases (show AnnotationTy.arrow a merged = out by simpa [eq,merge] using success)
          exact upper_arrow eq (ih _ _ _ merge)
      · simp [eq] at success

/-- A successful fuse represents the disjunction of both closed demand
observation sets, including nested arrows and overlapping record fields.
This is a fact about every probe, not just a successful test case. -/
theorem jointlyRefine_guarantees (l r m : AnnotationTy (Fin 0))
    (fused : jointlyRefine l r = some m) (t : CastTable) (p : MonoTy) :
    Guarantees t p (negative (anyAssignment 0) m) ↔
      Guarantees t p (negative (anyAssignment 0) l) ∧
      Guarantees t p (negative (anyAssignment 0) r) := by
  have same := fuseUpper_exact _ l r m fused
  exact ⟨fun h => ⟨fun n q need => h n q ((same t n q).mpr (.inl need)),
      fun n q need => h n q ((same t n q).mpr (.inr need))⟩,
    fun ⟨hl,hr⟩ n q need => ((same t n q).mp need).elim (hl n q) (hr n q)⟩

/-- For arbitrary valid lower producers, a representable common upper
demand is an exact centre, not merely a proposed example assignment.
The reverse implication uses only the frozen direction of coherence. -/
theorem jointlyRefine_sandwich (l r m : AnnotationTy (Fin 0))
    (fused : jointlyRefine l r = some m) (lowers : List MonoTy) :
    (∀ x ∈ lowers, ∀ t, Guarantees t x (negative (anyAssignment 0) m)) ↔
      ∃ p : MonoTy, ∃ d : Demand, p.Valid ∧ d.Valid ∧
        (∀ t, Guarantees t d p) ∧
        (∀ t, Guarantees t p (negative (anyAssignment 0) l) ∧
          Guarantees t p (negative (anyAssignment 0) r)) ∧
        (∀ x ∈ lowers, ∀ t, Guarantees t x d) := by
  constructor
  · intro lows
    have mirror := closed_annotation_mirrored m
    refine ⟨compiledPositive m,compiledNegative m,mirror.1,mirror.2.1,
      (fun t n q h => (mirror.2.2 _ _ _).mp h),?_,lows⟩
    intro t
    apply (jointlyRefine_guarantees l r m fused t _).mp
    exact fun n q h => (mirror.2.2 _ _ _).mpr h
  · rintro ⟨p,d,_,_,coherent,highs,lows⟩ x hx t n q ask
    apply lows x hx t n q
    apply coherent t n q
    exact (jointlyRefine_guarantees l r m fused t p).mpr (highs t) n q ask

#print axioms jointlyRefine_guarantees
#print axioms jointlyRefine_sandwich

end Ground

namespace Ground
private theorem fuseMany_observations (upper : List ClosedAnn) (acc merged : ClosedAnn)
    (ok : upper.foldlM jointlyRefine acc = some merged) (t : CastTable) (p : MonoTy) :
    Guarantees t p (compiledNegative merged) ↔
      Guarantees t p (compiledNegative acc) ∧
        ∀ a ∈ upper, Guarantees t p (compiledNegative a) := by
  induction upper generalizing acc merged with
  | nil =>
    change some acc = some merged at ok
    cases Option.some.inj ok
    simp
  | cons x tail ih =>
    rw [List.foldlM_cons] at ok
    cases eq : jointlyRefine acc x with
    | none => simp [eq] at ok
    | some y =>
      have remain : tail.foldlM jointlyRefine y = some merged := by simpa [eq] using ok
      have pair : Guarantees t p (compiledNegative y) ↔
          Guarantees t p (compiledNegative acc) ∧ Guarantees t p (compiledNegative x) :=
        jointlyRefine_guarantees acc x y eq t p
      rw [ih y merged remain,pair]
      simp only [List.forall_mem_cons,and_assoc]

theorem jointlyRefineMany_guarantees (upper : List (AnnotationTy (Fin 0)))
    (merged : AnnotationTy (Fin 0)) (ok : jointlyRefineMany upper = some merged)
    (t : CastTable) (p : MonoTy) :
    Guarantees t p (compiledNegative merged) ↔
      ∀ a ∈ upper, Guarantees t p (compiledNegative a) := by
  rw [fuseMany_observations upper .any merged ok]
  exact and_iff_right (type_any t p)


end Ground


namespace PrimitiveCase

inductive DistinctPrimitive : Probe → Probe → Prop
  | intBool : DistinctPrimitive .int .bool
  | intUnit : DistinctPrimitive .int .unit
  | boolUnit : DistinctPrimitive .bool .unit

private def PrimitiveClash {p : Polarity} (type : Ty Empty p) : Prop :=
  match p with
  | .demand => True
  | .producer => ∀ left right, DistinctPrimitive left right →
    Probe.holdsAt CastTable.empty 0 type left → Probe.holdsAt CastTable.empty 0 type right →
    ∀ tab depth q, Probe.holdsAt tab depth type q

private theorem primitive_union_view {c : CastTable} {d : Nat} {q : Probe} {a b : MonoTy} :
    Probe.holdsAt c d (.union a b) q ↔ Probe.holdsAt c d a q ∧ Probe.holdsAt c d b q  := by
  cases d <;> cases q <;> first | rfl | simp [Probe.holdsAt,Probe.step]

/-- A finite closed producer cannot advertise two distinct primitive
heads at the empty table unless its observations are already bottom.
This uses no statement about substituting or selecting a solver model. -/
private theorem primitive_clash {p : Polarity} (t : Ty Empty p) : PrimitiveClash t := by
  induction t using Ty.rec
    (motive_2 := fun _ _ => True) (motive_3 := fun _ _ => True)
  all_goals try exact True.intro
  case never =>
    rename_i mode
    cases mode
    · intro _ _ _ _ _ tab depth q
      cases depth <;> cases q <;> trivial
    · exact trivial
  case union left right leftIH rightIH =>
    intro a b distinct fa fb tab depth q
    have l := primitive_union_view.mp fa
    have r := primitive_union_view.mp fb
    exact primitive_union_view.mpr ⟨leftIH a b distinct l.1 r.1 tab depth q,
      rightIH a b distinct l.2 r.2 tab depth q⟩
  case arrow =>
    rename_i mode dom cod lo hi
    cases mode
    · intro _ _ distinct fa _
      cases distinct <;> contradiction
    · trivial
  case record =>
    rename_i mode fields ih
    cases mode
    · intro _ _ distinct fa _
      cases distinct <;> contradiction
    · trivial
  case tycon =>
    rename_i mode family args ih
    cases mode
    · cases args <;> intro _ _ distinct fa _
      all_goals cases distinct <;> first | contradiction | simp [Probe.holdsAt,Probe.step,CastTable.empty] at fa
    · trivial
  all_goals (rename_i mode; cases mode <;>
    first
    | (intro _ _ distinct fa fb; cases distinct <;> first | contradiction | simp [Probe.holdsAt,Probe.step,CastTable.empty] at fa fb)
    | exact True.intro)

theorem incompatible_primitive_uppers_force_both_views_to_bottom {n : Nat}
    (x : Assignment n) (coh : Coherent x) (i : Fin n)
    (a b : Probe) (distinct : DistinctPrimitive a b)
    (first : Probe.holdsAt CastTable.empty 0 (x .producer i) a)
    (second : Probe.holdsAt CastTable.empty 0 (x .producer i) b) :
    ∀ p tab depth q, Probe.holdsAt tab depth (x p i) q := by
  have lower := primitive_clash (x .producer i) a b distinct first second
  intro p tab depth q
  cases p
  · exact lower tab depth q
  · exact (coh i).2.2 tab depth q (lower tab depth q)

#print axioms incompatible_primitive_uppers_force_both_views_to_bottom

private inductive PrimitiveUpper
  | int | bool | unit | any | never
  deriving DecidableEq

private def PrimitiveUpper.view : PrimitiveUpper → Demand
  | .int => .int
  | .bool => .bool
  | .unit => .unit
  | .any => .any
  | .never => .never

private def PrimitiveUpper.meet : PrimitiveUpper → PrimitiveUpper → PrimitiveUpper
  | .any,b => b
  | a,.any => a
  | a,b => if a = b then a else .never

private def AllGuarantees (p : MonoTy) (d : Demand) : Prop := ∀ c, Guarantees c p d

private theorem top_upper (p : MonoTy) : AllGuarantees p .any := by
  intro c n q ask
  cases n <;> cases q <;> first | contradiction | (cases p <;> trivial)

private theorem bottom_upper_implies (p : MonoTy) (d : Demand) :
    AllGuarantees p .never → AllGuarantees p d := by
  intro h c n q _
  apply h
  cases n <;> cases q <;> trivial

private theorem primitive_pair (p : MonoTy) {a b : Probe} (clash : DistinctPrimitive a b)
    (hi : Probe.holdsAt CastTable.empty 0 p a) (hj : Probe.holdsAt CastTable.empty 0 p b) :
    AllGuarantees p .never := fun c depth q _ => primitive_clash p a b clash hi hj c depth q

private theorem int_bool_pair (p : MonoTy) :
    AllGuarantees p .int ∧ AllGuarantees p .bool → AllGuarantees p .never := by
  intro h
  exact primitive_pair p .intBool (h.1 CastTable.empty 0 .int (.inl rfl)) (h.2 CastTable.empty 0 .bool (.inl rfl))

private theorem int_unit_pair (p : MonoTy) :
    AllGuarantees p .int ∧ AllGuarantees p .unit → AllGuarantees p .never := by
  intro h
  exact primitive_pair p .intUnit (h.1 CastTable.empty 0 .int (.inl rfl)) (h.2 CastTable.empty 0 .unit (.inl rfl))

private theorem bool_unit_pair (p : MonoTy) :
    AllGuarantees p .bool ∧ AllGuarantees p .unit → AllGuarantees p .never := by
  intro h
  exact primitive_pair p .boolUnit (h.1 CastTable.empty 0 .bool (.inl rfl)) (h.2 CastTable.empty 0 .unit (.inl rfl))

/-- This equivalence is deliberately global in the cast table.
For one arbitrary fixed table, a cast might make Int and Bool
compatible and the same primitive meet would be unjustified. -/
theorem primitive_meet_exact (p : MonoTy) (a b : PrimitiveUpper) :
    AllGuarantees p (PrimitiveUpper.meet a b).view ↔ AllGuarantees p a.view ∧ AllGuarantees p b.view := by
  cases a <;> cases b <;>
    simp [PrimitiveUpper.meet,PrimitiveUpper.view,top_upper p]
  all_goals try exact bottom_upper_implies p _
  all_goals
    constructor
    · intro h
      exact ⟨bottom_upper_implies p _ h,bottom_upper_implies p _ h⟩
    · intro h
      first | exact h.1 | exact h.2 | exact int_bool_pair p h | exact int_bool_pair p ⟨h.2,h.1⟩ |
        exact int_unit_pair p h | exact int_unit_pair p ⟨h.2,h.1⟩ |
        exact bool_unit_pair p h | exact bool_unit_pair p ⟨h.2,h.1⟩

#print axioms primitive_meet_exact

private theorem primitive_fold_aux (p : MonoTy) (xs : List PrimitiveUpper) (seed : PrimitiveUpper) :
    AllGuarantees p ((xs.foldl PrimitiveUpper.meet seed).view) ↔
      AllGuarantees p seed.view ∧ ∀ a ∈ xs, AllGuarantees p a.view := by
  induction xs generalizing seed with
  | nil => simp
  | cons hd tail ih =>
    rw [List.foldl_cons,ih,primitive_meet_exact]
    simp only [List.forall_mem_cons,and_assoc]

private theorem primitive_fold (p : MonoTy) (xs : List PrimitiveUpper) :
    AllGuarantees p ((xs.foldl PrimitiveUpper.meet .any).view) ↔
      ∀ a ∈ xs, AllGuarantees p a.view := by
  rw [primitive_fold_aux]
  exact and_iff_right (top_upper p)

private def PrimitiveUpper.ann : PrimitiveUpper → AnnotationTy (Fin 0)
  | .int => .int
  | .bool => .bool
  | .unit => .unit
  | .any => .any
  | .never => .never

private def primPositive (a : PrimitiveUpper) : MonoTy :=
  (a.ann.toTy .producer).subst (fun _ i => Fin.elim0 i)

private theorem primitive_mirror (a : PrimitiveUpper) : Mirrored (primPositive a) a.view := by
  cases a with
  | int => exact Ground.closed_annotation_mirrored .int
  | bool => exact Ground.closed_annotation_mirrored .bool
  | unit => exact Ground.closed_annotation_mirrored .unit
  | any => exact Ground.closed_annotation_mirrored .any
  | never => exact Ground.closed_annotation_mirrored .never


private abbrev Upper := AnnotationTy (Fin 0)

private abbrev capView (a : Upper) : Demand := Ground.compiledNegative a

private inductive Row (n : Nat)
  | edge : Fin n → Fin n → Row n
  | lower : MonoTy → Fin n → Row n
  | upper : Fin n → Upper → Row n
  | interval : Fin n → MonoTy → Upper → Row n
  | closed : MonoTy → Demand → Row n

private def capRaw (cap : Upper) {n : Nat} : Ty (Fin n) .demand :=
  reopenGround (capView cap)

private def Row.bound {n : Nat} : Row n → Bound (Fin n)
  | .edge i j => .accepts (.param i) (.param j)
  | .lower lo j => .accepts (reopenGround lo) (.param j)
  | .upper i cap => .accepts (.param i) (capRaw cap)
  | .interval i lo cap => .within i (reopenGround lo) (capRaw cap)
  | .closed lo hi => .accepts (reopenGround lo) (reopenGround hi)

private def readName {n : Nat} {p : Polarity} : Ty (Fin n) p → Option (Fin n)
  | .param i => some i
  | _ => none

private theorem readName_eq {n : Nat} {p : Polarity} {t : Ty (Fin n) p} {i : Fin n}
    (h : readName t = some i) : t = .param i := by
  cases t <;> simp_all [readName]

/-- No hypothesis about the size or syntax of a closed producer is needed.
Only the original syntax, not its appearance after substituting top, is
used to establish that it is independent of the telescope. -/
private def readClosed {n : Nat} {p : Polarity} (t : Ty (Fin n) p) : Option (Ty Empty p) :=
  let closed := t.subst (Ground.anyAssignment n)
  if t = reopenGround closed then some closed else none

private theorem readClosed_eq {n : Nat} {p : Polarity} {t : Ty (Fin n) p} {u : Ty Empty p}
    (h : readClosed t = some u) : t = reopenGround u := by
  dsimp only [readClosed] at h
  split at h
  · rename_i eq
    rw [← Option.some.inj h]
    exact eq
  · contradiction

/-- A closed cap is re-encoded as a mirrored type annotation.
Readback, not the ability to erase its variables, certifies the row. -/
private def readCap {n : Nat} (t : Ty (Fin n) .demand) : Option Upper := do
  let closed ← readClosed t
  let annotation ← Ground.readAnnotation closed
  if t = capRaw annotation then some annotation else none

private theorem readCap_eq {n : Nat} {t : Ty (Fin n) .demand} {cap : Upper}
    (h : readCap t = some cap) : t = capRaw cap := by
  obtain ⟨_,_,rest⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨annotation,_,h⟩ := Option.bind_eq_some_iff.mp rest
  change (if t = capRaw annotation then some annotation else none) = some cap at h
  split at h
  · rename_i eq
    cases Option.some.inj h
    exact eq
  · contradiction

private def readRow {n : Nat} : Bound (Fin n) → Option (Row n)
  | .accepts lo hi =>
    match readName lo, readName hi with
    | some i,some j => some (.edge i j)
    | none,some j => (readClosed lo).map (fun t => .lower t j)
    | some i,none => (readCap hi).map (.upper i)
    | none,none => do
      let a ← readClosed lo
      let b ← readClosed hi
      some (.closed a b)
  | .within i lo hi => do
    let a ← readClosed lo
    let b ← readCap hi
    some (.interval i a b)
  | .subtype _ _ => none

private theorem readRow_eq {n : Nat} {row : Bound (Fin n)} {parsed : Row n}
    (h : readRow row = some parsed) : parsed.bound = row := by
  cases row with
  | subtype => contradiction
  | within i lo hi =>
    obtain ⟨l,hl,r⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨u,hu,eq⟩ := Option.bind_eq_some_iff.mp r
    cases Option.some.inj eq
    rw [readClosed_eq hl,readCap_eq hu]
    rfl
  | accepts lo hi =>
    cases p : readName lo <;> cases d : readName hi <;> simp only [readRow,p,d] at h
    · obtain ⟨l,hl,r⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨u,hu,eq⟩ := Option.bind_eq_some_iff.mp r
      cases Option.some.inj eq
      rw [readClosed_eq hl,readClosed_eq hu]
      rfl
    · obtain ⟨l,hl,eq⟩ := Option.map_eq_some_iff.mp h
      subst parsed
      rw [readClosed_eq hl,readName_eq d]
      rfl
    · obtain ⟨u,hu,eq⟩ := Option.map_eq_some_iff.mp h
      subst parsed
      rw [readName_eq p,readCap_eq hu]
      rfl
    · cases Option.some.inj h
      rw [readName_eq p,readName_eq d]
      rfl

private abbrev next {n : Nat} (rows : List (Row n)) : Fin n → List (Fin n) :=
  Ground.successors (Ground.bareEdges (rows.map Row.bound))

private def Row.atUpper {n : Nat} (i : Fin n) : Row n → Option Upper
  | .upper j a | .interval j _ a => if j = i then some a else none
  | _ => none

private def uppers {n : Nat} (rows : List (Row n)) (i : Fin n) : List Upper :=
  rows.filterMap (Row.atUpper i)

private def reachable {n : Nat} (rows : List (Row n)) (i : Fin n) : List Upper :=
  let missing := Ground.remainder (next rows) (List.finRange n) [i]
  (List.finRange n).flatMap fun j => if Ground.hasName missing j then [] else uppers rows j

private theorem member_reachable {n : Nat} (rows : List (Row n)) (i : Fin n) (a : Upper) :
    a ∈ reachable rows i ↔ ∃ j, Ground.Reaches (next rows) i j ∧ a ∈ uppers rows j := by
  unfold reachable
  simp only [List.mem_flatMap,List.mem_finRange,true_and,Ground.hasName_iff]
  refine exists_congr fun j => ?_
  by_cases miss : j ∈ Ground.remainder (next rows) (List.finRange n) [i]
  · have notPath : ¬ Ground.Reaches (next rows) i j :=
      fun path => (Ground.remainder_exact _ _ _).mpr path miss
    simp [miss,notPath]
  · have path := (Ground.remainder_exact _ _ _).mp miss
    simp [miss,path]

private def atomCap : Upper → Option PrimitiveUpper
  | .int => some .int
  | .bool => some .bool
  | .unit => some .unit
  | .any => some .any
  | .never => some .never
  | _ => none

private theorem atomCap_eq {a : Upper} {p : PrimitiveUpper}
    (r : atomCap a = some p) : a = p.ann := by
  cases a <;> try contradiction
  all_goals cases Option.some.inj r; rfl

private def atomCaps : List Upper → Option (List PrimitiveUpper)
  | [] => some []
  | a::as => do
    let p ← atomCap a
    let rest ← atomCaps as
    some (p::rest)

private theorem atomCaps_eq {xs : List Upper} {ps : List PrimitiveUpper}
    (r : atomCaps xs = some ps) : xs = ps.map PrimitiveUpper.ann := by
  induction xs generalizing ps with
  | nil => cases Option.some.inj r; rfl
  | cons a tail ih =>
    obtain ⟨p,which,more⟩ := Option.bind_eq_some_iff.mp r
    obtain ⟨rest,others,eq⟩ := Option.bind_eq_some_iff.mp more
    cases Option.some.inj eq
    simp only [List.map_cons,← atomCap_eq which,← ih others]

private theorem capView_atom (p : PrimitiveUpper) : capView p.ann = p.view := by
  cases p <;> rfl

/-- Primitive heads have an exact common demand even at an
incompatible pair. Compound caps are admitted only when the existing
verified fusion can express all their observations together. -/
private def chooseCaps (caps : List Upper) : Option Upper :=
  match atomCaps caps with
  | some ps => some ((ps.foldl PrimitiveUpper.meet .any).ann)
  | none => Ground.jointlyRefineMany caps

private theorem chooseCaps_exact (caps : List Upper) (chosen : Upper) (w : chooseCaps caps = some chosen)
    (p : MonoTy) : AllGuarantees p (capView chosen) ↔ ∀ a ∈ caps, AllGuarantees p (capView a) := by
  cases read : atomCaps caps with
  | none =>
    have ok : Ground.jointlyRefineMany caps = some chosen := by simpa [chooseCaps,read] using w
    constructor
    · intro passed a mem table
      exact (Ground.jointlyRefineMany_guarantees caps chosen ok table p).mp (passed table) a mem
    · intro passed table
      exact (Ground.jointlyRefineMany_guarantees caps chosen ok table p).mpr
        (fun a mem => passed a mem table)
  | some ps =>
    have eq : (ps.foldl PrimitiveUpper.meet .any).ann = chosen := by simpa [chooseCaps,read] using w
    subst chosen
    rw [capView_atom,primitive_fold p ps,atomCaps_eq read]
    constructor
    · intro find a seen
      obtain ⟨b,mem,rfl⟩ := List.mem_map.mp seen
      rw [capView_atom]
      exact find b mem
    · intro find b mem
      rw [← capView_atom b]
      exact find b.ann (List.mem_map_of_mem mem)

private def chosen {n : Nat} (rows : List (Row n)) (i : Fin n) : Option Upper :=
  chooseCaps (reachable rows i)

private def allChosen {n : Nat} (rows : List (Row n)) : Bool :=
  (List.finRange n).all fun i => (chosen rows i).isSome

private abbrev selected {n : Nat} (rows : List (Row n)) (i : Fin n) : Upper :=
  (chosen rows i).getD .any

private theorem choose_readback {n : Nat} (rows : List (Row n)) (all : allChosen rows = true) (i : Fin n) :
    chosen rows i = some (selected rows i) := by
  have hit := List.all_eq_true.mp all i (List.mem_finRange i)
  cases got : chosen rows i with
  | none => simp [got] at hit
  | some c => simp only [selected,got,Option.getD_some]

private def assignment {n : Nat} (rows : List (Row n)) : Assignment n :=
  Ground.cachedAssignment (selected rows)

private theorem assignment_view {n : Nat} (rows : List (Row n)) (i : Fin n) :
    assignment rows .demand i = capView (selected rows i) :=
  (Ground.cached_views (selected rows) i).2

private theorem assignment_mirrored {n : Nat} (rows : List (Row n)) (i : Fin n) :
    Mirrored (assignment rows .producer i) (assignment rows .demand i) := by
  obtain ⟨first,last⟩ := Ground.cached_views (selected rows) i
  change Mirrored (Ground.cachedAssignment (selected rows) .producer i)
    (Ground.cachedAssignment (selected rows) .demand i)
  rw [first,last]
  exact Ground.closed_annotation_mirrored _

private theorem assignment_coherent {n : Nat} (rows : List (Row n)) : Coherent (assignment rows) :=
  Ground.cached_coherent (selected rows)

private theorem chosen_exact {n : Nat} (rows : List (Row n)) (ready : allChosen rows = true)
    (i : Fin n) (p : MonoTy) :
    AllGuarantees p (assignment rows .demand i) ↔
      ∀ a ∈ reachable rows i, AllGuarantees p (capView a) := by
  rw [assignment_view]
  exact chooseCaps_exact _ _ (choose_readback rows ready i) p

private abbrev AllRows {n : Nat} (rows : List (Row n)) (x : Assignment n) : Prop :=
  ∀ b ∈ rows.map Row.bound, Centers.Holds x b

private theorem Row.holds_of_mem {n : Nat} {rows : List (Row n)} {r : Row n}
    (member : r ∈ rows) {x : Assignment n} (old : AllRows rows x) :
    Centers.Holds x r.bound := old _ (List.mem_map_of_mem member)

private theorem capRaw_subst {n : Nat} (a : Upper) (x : Assignment n) :
    (capRaw a).subst x = capView a := reopenGround_subst _ _

private theorem upper_mem {n : Nat} (rows : List (Row n)) (i : Fin n) (a : Upper) :
    a ∈ uppers rows i ↔ Row.upper i a ∈ rows ∨ ∃ l, Row.interval i l a ∈ rows := by
  unfold uppers
  constructor
  · intro seen
    obtain ⟨r,mem,e⟩ := List.mem_filterMap.mp seen
    cases r <;> try contradiction
    case upper j b =>
      change (if j = i then some b else none) = some a at e
      split at e
      · rename_i eq
        subst j
        cases Option.some.inj e
        exact .inl mem
      · contradiction
    case interval j l b =>
      change (if j = i then some b else none) = some a at e
      split at e
      · rename_i eq
        subst j
        cases Option.some.inj e
        exact .inr ⟨l,mem⟩
      · contradiction
  · rintro (plain | ⟨l,centred⟩)
    · exact List.mem_filterMap.mpr ⟨_,plain,by simp [Row.atUpper]⟩
    · exact List.mem_filterMap.mpr ⟨_,centred,by simp [Row.atUpper]⟩

private theorem upper_of_old {n : Nat} (rows : List (Row n)) (x : Assignment n)
    (old : AllRows rows x) (i : Fin n) (a : Upper) (seen : a ∈ uppers rows i) :
    AllGuarantees (x .producer i) (capView a) := by
  rcases (upper_mem rows i a).mp seen with plain | ⟨l,centred⟩
  · have w := Row.holds_of_mem plain old
    change Accepts CastTable.empty (x .producer i) ((capRaw a).subst x) at w
    rw [capRaw_subst] at w
    exact (Ground.closed_polar_all_iff _ _).mp w.2.2
  · have w := Row.holds_of_mem centred old
    change x.Within i ((reopenGround l).subst x) ((capRaw a).subst x) at w
    rw [reopenGround_subst,capRaw_subst] at w
    exact fun c => (w.2.2 c).2.2

private theorem close_under_reachable {n : Nat} (rows : List (Row n)) (ready : allChosen rows = true) (x : Assignment n)
    (coh : Coherent x) (old : AllRows rows x) (i : Fin n) (lo : MonoTy)
    (prior : AllGuarantees lo (x .demand i)) :
    AllGuarantees lo (assignment rows .demand i) := by
  apply (chosen_exact rows ready i lo).mpr
  intro a access
  obtain ⟨j,path,has⟩ := (member_reachable rows i a).mp access
  have forces := Ground.reachable_upper_transfer (rows.map Row.bound) x coh old i j path _
    (upper_of_old rows x old j a has)
  exact fun c d q h => prior c d q ((coh i).2.2 c d q (forces c d q h))

private theorem chosen_passes_reachable {n : Nat} (rows : List (Row n))
    (ready : allChosen rows = true) (i : Fin n)
    (a : Upper) (haveCap : a ∈ reachable rows i) :
    AllGuarantees (assignment rows .producer i) (capView a) := by
  apply (chosen_exact rows ready i (assignment rows .producer i)).mp _ a haveCap
  intro c d q h
  exact ((assignment_mirrored rows i).2.2 c d q).mpr h

private theorem prepend_path {n : Nat} {go : Fin n → List (Fin n)} {i j k : Fin n}
    (edge : j ∈ go i) (path : Ground.Reaches go j k) : Ground.Reaches go i k := by
  induction path with
  | self => exact .step .self edge
  | step _ e ih => exact .step ih e

/-- Do not pick a witness from a bounded list. For each name use the
meet of every upper demand reachable along the finite graph. Any
assignment satisfying the read rows also forces each closed lower
to pass this choice. All original rows then hold at the chosen one. -/
private theorem assignment_preserves {n : Nat} (rows : List (Row n))
    (ready : allChosen rows = true) (x : Assignment n)
    (coh : Coherent x) (old : AllRows rows x) : AllRows rows (assignment rows) := by
  intro b reader
  obtain ⟨r,mem,rfl⟩ := List.mem_map.mp reader
  let z := assignment rows
  have original := Row.holds_of_mem mem old
  cases r with
  | edge i j =>
    change Accepts CastTable.empty (z .producer i) (z .demand j)
    refine ⟨(assignment_mirrored rows i).1,(assignment_mirrored rows j).2.1,?_⟩
    apply (Ground.closed_polar_all_iff _ _).mpr
    apply (chosen_exact rows ready j (z .producer i)).mpr
    intro a seen
    obtain ⟨k,path,has⟩ := (member_reachable rows j a).mp seen
    have e := (Ground.bare_edge_membership (rows.map Row.bound) i j).mpr
      (List.mem_map_of_mem (f := Row.bound) mem)
    exact chosen_passes_reachable rows ready i a ((member_reachable rows i a).mpr ⟨k,prepend_path e path,has⟩)
  | lower lo i =>
    change Accepts CastTable.empty ((reopenGround lo).subst z) (z .demand i)
    change Accepts CastTable.empty ((reopenGround lo).subst x) (x .demand i) at original
    rw [reopenGround_subst] at original ⊢
    refine ⟨original.1,(assignment_mirrored rows i).2.1,?_⟩
    exact close_under_reachable rows ready x coh old i lo
      ((Ground.closed_polar_all_iff _ _).mp original.2.2) CastTable.empty
  | upper i cap =>
    change Accepts CastTable.empty (z .producer i) ((capRaw cap).subst z)
    rw [capRaw_subst]
    refine ⟨(assignment_mirrored rows i).1,(Ground.closed_annotation_mirrored cap).2.1,?_⟩
    exact chosen_passes_reachable rows ready i cap
      ((member_reachable rows i cap).mpr ⟨i,.self,(upper_mem rows i cap).mpr (.inl mem)⟩) CastTable.empty
  | interval i lo cap =>
    change z.Within i ((reopenGround lo).subst z) ((capRaw cap).subst z)
    change x.Within i ((reopenGround lo).subst x) ((capRaw cap).subst x) at original
    rw [reopenGround_subst,capRaw_subst] at original ⊢
    refine ⟨original.1,(Ground.closed_annotation_mirrored cap).2.1,?_⟩
    intro c
    exact ⟨close_under_reachable rows ready x coh old i lo (fun table => (original.2.2 table).1) c,
      (fun d q h => ((assignment_mirrored rows i).2.2 c d q).mpr h),
      chosen_passes_reachable rows ready i cap
        ((member_reachable rows i cap).mpr ⟨i,.self,(upper_mem rows i cap).mpr (.inr ⟨lo,mem⟩)⟩) c⟩
  | closed lo hi =>
    change Accepts CastTable.empty ((reopenGround lo).subst z) ((reopenGround hi).subst z)
    change Accepts CastTable.empty ((reopenGround lo).subst x) ((reopenGround hi).subst x) at original
    simp only [reopenGround_subst] at original ⊢
    exact original

#print axioms assignment_preserves
private abbrev Pair {n : Nat} (a : Ty (Fin n) .producer) (b : Ty (Fin n) .demand)
    (x : Assignment n) : Prop := Accepts CastTable.empty (a.subst x) (b.subst x)

private def SlotPair (a : TyArgs Empty .producer) (b : TyArgs Empty .demand) : Prop :=
  a.Valid ∧ b.Valid ∧ a.modes = b.modes ∧ Applied.SlotTests CastTable.empty a b

private theorem union_pair (l r : MonoTy) (d : Demand) :
    Accepts CastTable.empty (.union l r) d ↔
      Accepts CastTable.empty l d ∧ Accepts CastTable.empty r d := by
  have lemma : Guarantees CastTable.empty (.union l r) d ↔
      Guarantees CastTable.empty l d ∧ Guarantees CastTable.empty r d := Ground.type_union _ _ _ _
  constructor
  · intro h
    obtain ⟨left,right⟩ := lemma.mp h.2.2
    exact ⟨⟨h.1.1,h.2.1,left⟩,⟨h.1.2,h.2.1,right⟩⟩
  · rintro ⟨left,right⟩
    exact ⟨⟨left.1,right.1⟩,left.2.1,lemma.mpr ⟨left.2.2,right.2.2⟩⟩

private theorem inter_pair (a : MonoTy) (l r : Demand) :
    Accepts CastTable.empty a (.inter l r) ↔
      Accepts CastTable.empty a l ∧ Accepts CastTable.empty a r := by
  have lemma : Guarantees CastTable.empty a (.inter l r) ↔
      Guarantees CastTable.empty a l ∧ Guarantees CastTable.empty a r := Ground.type_inter _ _ _ _
  constructor
  · intro h
    obtain ⟨left,right⟩ := lemma.mp h.2.2
    exact ⟨⟨h.1,h.2.1.1,left⟩,⟨h.1,h.2.1.2,right⟩⟩
  · rintro ⟨left,right⟩
    exact ⟨left.1,⟨left.2.1,right.2.1⟩,lemma.mpr ⟨left.2.2,right.2.2⟩⟩

private theorem arrow_pair (l : Demand) (r a : MonoTy) (b : Demand) :
    Accepts CastTable.empty (.arrow l r) (.arrow a b) ↔
      Accepts CastTable.empty a l ∧ Accepts CastTable.empty r b := by
  constructor
  · intro h
    obtain ⟨inp,out⟩ := Ground.arrow_forward l r a b h.2.2
    exact ⟨⟨h.2.1.1,h.1.1,inp⟩,⟨h.1.2,h.2.1.2,out⟩⟩
  · rintro ⟨inp,out⟩
    exact ⟨⟨inp.2.1,out.1⟩,⟨inp.1,out.2.1⟩,
      Ground.arrow_backward l r a b inp.2.2
        ((Ground.closed_polar_all_iff _ _).mp out.2.2) CastTable.empty⟩

private theorem applied_pair (f : Nat) (a : TyArgs Empty .producer) (b : TyArgs Empty .demand) :
    Accepts CastTable.empty (.tycon f a) (.tycon f b) ↔ SlotPair a b := by
  constructor
  · intro h
    obtain ⟨_,modes,tests⟩ := Ground.types_applied_forward f f a b h.2.2
    exact ⟨h.1,h.2.1,modes,tests⟩
  · rintro ⟨va,vb,modes,tests⟩
    by_cases used : b.modes ≠ []
    · exact (Applied.accepts_iff _ f f a b used).mpr ⟨va,vb,rfl,modes,tests⟩
    · have empty : b.modes = [] := by simpa using used
      cases b <;> simp only [TyArgs.modes,List.cons_ne_nil] at empty
      cases a <;> simp only [TyArgs.modes,List.cons_ne_nil] at modes
      have slots : ∀ t, Ground.Slots t .nil .nil := by
        intro t depth _ probe h
        cases depth <;> cases probe <;> simp [slotHolds,Probe.holdsAt,Probe.step] at h
      exact ⟨va,vb,Ground.types_applied_backward f .nil .nil rfl slots CastTable.empty⟩

private theorem cov_pair (a : MonoTy) (b : Demand) (as : TyArgs Empty .producer)
    (bs : TyArgs Empty .demand) :
    SlotPair (.cov a as) (.cov b bs) ↔ Accepts CastTable.empty a b ∧ SlotPair as bs := by
  constructor
  · rintro ⟨⟨va,vas⟩,⟨vb,vbs⟩,modes,tests⟩
    obtain ⟨h,t⟩ := (Applied.cov_iff _ a b as bs).mp tests
    exact ⟨⟨va,vb,h⟩,⟨vas,vbs,(List.cons.inj modes).2,t⟩⟩
  · rintro ⟨⟨va,vb,h⟩,vas,vbs,modes,t⟩
    exact ⟨⟨va,vas⟩,⟨vb,vbs⟩,by change Variance.covariant :: as.modes = Variance.covariant :: bs.modes; rw [modes],
      (Applied.cov_iff _ a b as bs).mpr ⟨h,t⟩⟩

private theorem contra_pair (a : Demand) (b : MonoTy) (as : TyArgs Empty .producer)
    (bs : TyArgs Empty .demand) :
    SlotPair (.contra a as) (.contra b bs) ↔ Accepts CastTable.empty b a ∧ SlotPair as bs := by
  constructor
  · rintro ⟨⟨va,vas⟩,⟨vb,vbs⟩,modes,tests⟩
    obtain ⟨h,t⟩ := (Applied.contra_empty_iff a b as bs).mp tests
    exact ⟨⟨vb,va,h⟩,⟨vas,vbs,(List.cons.inj modes).2,t⟩⟩
  · rintro ⟨⟨vb,va,h⟩,vas,vbs,modes,t⟩
    exact ⟨⟨va,vas⟩,⟨vb,vbs⟩,by change Variance.contravariant :: as.modes = Variance.contravariant :: bs.modes; rw [modes],
      (Applied.contra_empty_iff a b as bs).mpr ⟨h,t⟩⟩

/-- An invariant overlapping pair needs both internal checks and both
cross checks. Omitting the former would introduce an empty interval. -/
private theorem inv_pair (a c : MonoTy) (b d : Demand) (as : TyArgs Empty .producer)
    (bs : TyArgs Empty .demand) :
    SlotPair (.inv a b as) (.inv c d bs) ↔
      (Accepts CastTable.empty a b ∧ Accepts CastTable.empty c d) ∧
      ((Accepts CastTable.empty a d ∧ Accepts CastTable.empty c b) ∧ SlotPair as bs) := by
  constructor
  · rintro ⟨⟨va,vb,ab,vas⟩,⟨vc,vd,cd,vbs⟩,modes,tests⟩
    obtain ⟨ad,cb,t⟩ := (Applied.inv_iff _ a c b d as bs).mp tests
    exact ⟨⟨⟨va,vb,ab _⟩,⟨vc,vd,cd _⟩⟩,
      ⟨⟨va,vd,ad _⟩,⟨vc,vb,cb _⟩⟩,⟨vas,vbs,(List.cons.inj modes).2,t⟩⟩
  · rintro ⟨⟨ab,cd⟩,⟨ad,cb⟩,vas,vbs,modes,t⟩
    have all {p q} (h : Accepts CastTable.empty p q) : AllGuarantees p q :=
      (Ground.closed_polar_all_iff _ _).mp h.2.2
    exact ⟨⟨ab.1,ab.2.1,all ab,vas⟩,⟨cd.1,cd.2.1,all cd,vbs⟩,
      by change Variance.invariant :: as.modes = Variance.invariant :: bs.modes; rw [modes],
      (Applied.inv_iff _ a c b d as bs).mpr ⟨all ad,all cb,t⟩⟩

private theorem unused_pair (a : TyArgs Empty .producer) (b : TyArgs Empty .demand) :
    SlotPair (.unused a) (.unused b) ↔ SlotPair a b := by
  constructor
  · rintro ⟨va,vb,modes,tests⟩
    exact ⟨va,vb,(List.cons.inj modes).2,(Applied.unused_iff _ a b).mp tests⟩
  · rintro ⟨va,vb,modes,tests⟩
    exact ⟨va,vb,by change Variance.unused :: a.modes = Variance.unused :: b.modes; rw [modes],(Applied.unused_iff _ a b).mpr tests⟩


private def mergeRows {n : Nat} (l r : Option (List (Row n))) : Option (List (Row n)) := do
  let a ← l
  let b ← r
  pure (a ++ b)

private abbrev ExactRows {n : Nat} (read : Option (List (Row n))) (P : Assignment n → Prop) : Prop :=
  ∀ rows, read = some rows → ∀ x, AllRows rows x ↔ P x

private theorem ExactRows.merge {n : Nat} {l r : Option (List (Row n))}
    {P Q : Assignment n → Prop} (left : ExactRows l P) (right : ExactRows r Q) :
    ExactRows (mergeRows l r) (fun x => P x ∧ Q x) := by
  intro rows got x
  obtain ⟨a,ha,third⟩ := Option.bind_eq_some_iff.mp got
  obtain ⟨b,hb,eq⟩ := Option.bind_eq_some_iff.mp third
  cases Option.some.inj eq
  simp only [AllRows,List.map_append,List.forall_mem_append]
  exact and_congr (left a ha x) (right b hb x)

private theorem ExactRows.as {n : Nat} {read : Option (List (Row n))}
    {P Q : Assignment n → Prop} (proof : ExactRows read P) (eq : ∀ x, P x ↔ Q x) :
    ExactRows read Q := fun rows got x => (proof rows got x).trans (eq x)

private theorem ExactRows.absent {n : Nat} {P : Assignment n → Prop} :
    ExactRows none P := by intro _ h; contradiction

private theorem ExactRows.empty {n : Nat} {P : Assignment n → Prop}
    (always : ∀ x, P x) : ExactRows (some []) P := by
  intro r eq x
  cases Option.some.inj eq
  exact ⟨fun _ => always x,fun _ i h => by simp at h⟩

private theorem ExactRows.row {n : Nat} (r : Row n) :
    ExactRows (some [r]) (fun x => Centers.Holds x r.bound) := by
  intro rs eq _
  cases Option.some.inj eq
  simp only [AllRows,List.map_singleton,List.forall_mem_singleton]

private theorem closed_int_bool_impossible {n : Nat} (x : Assignment n) :
    ¬ Centers.Holds x (Row.closed .int .bool).bound := by
  intro h
  change Accepts CastTable.empty .int .bool at h
  have bad := h.2.2 0 .bool (.inl rfl)
  exact bad.elim (by intro e; cases e) id

private theorem ExactRows.impossible {n : Nat} {P : Assignment n → Prop}
    (no : ∀ x, ¬ P x) : ExactRows (some [.closed .int .bool]) P :=
  (ExactRows.row (.closed .int .bool)).as fun x =>
    ⟨fun clash => (closed_int_bool_impossible x clash).elim,fun h => (no x h).elim⟩

private theorem modes_subst {n : Nat} {p : Polarity} (a : TyArgs (Fin n) p) (x : Assignment n) :
    (a.subst x).modes = a.modes := by
  induction a using TyArgs.rec (motive_1 := fun _ _ => True) (motive_3 := fun _ _ => True)
  all_goals try exact True.intro
  all_goals simp_all [TyArgs.modes,TyArgs.subst]

private theorem mismatched_head {n : Nat} (f g : Nat) (a : TyArgs (Fin n) .producer)
    (b : TyArgs (Fin n) .demand) (mismatch : ¬ (f = g ∧ a.modes = b.modes)) :
    ExactRows (some [.closed .int .bool]) (Pair (.tycon f a) (.tycon g b)) := by
  apply ExactRows.impossible
  intro x h
  have fit : Accepts CastTable.empty (.tycon f (a.subst x)) (.tycon g (b.subst x)) := h
  obtain ⟨identity,modes,_⟩ := Ground.types_applied_forward f g _ _ fit.2.2
  exact mismatch ⟨identity,by simpa only [modes_subst] using modes⟩

/- The mutually recursive executable reader only builds lists.
Its semantic proofs below do not enter the definition or its runtime
axiom footprint. All recursive calls decrease actual syntax size. -/
mutual
  private def compareRows {n : Nat} (a : Ty (Fin n) .producer) (b : Ty (Fin n) .demand) :
      Option (List (Row n)) :=
    match readRow (.accepts a b) with
    | some row => some [row]
    | none =>
      match a,b with
      | .union l r, d => mergeRows (compareRows l d) (compareRows r d)
      | p, .inter l r => mergeRows (compareRows p l) (compareRows p r)
      | .arrow a b, .arrow c d => mergeRows (compareRows c a) (compareRows b d)
      | .tycon f a, .tycon g b =>
        if f = g ∧ a.modes = b.modes then slotRows a b else some [.closed .int .bool]
      | _,_ => none
  termination_by Ground.nodes a + Ground.nodes b
  decreasing_by
    all_goals
      simp_wf
      try simp only [Ground.nodes]
      try simp only [Ground.argsSize]
      try simp only [Polarity.flip]
      omega

  private def slotRows {n : Nat} (a : TyArgs (Fin n) .producer) (b : TyArgs (Fin n) .demand) :
      Option (List (Row n)) :=
    match a,b with
    | .nil,.nil => some []
    | .cov p as,.cov d bs => mergeRows (compareRows p d) (slotRows as bs)
    | .contra d as,.contra p bs => mergeRows (compareRows p d) (slotRows as bs)
    | .inv a b as,.inv c d bs =>
      mergeRows (mergeRows (compareRows a b) (compareRows c d))
        (mergeRows (mergeRows (compareRows a d) (compareRows c b)) (slotRows as bs))
    | .unused as,.unused bs => slotRows as bs
    | _,_ => none
  termination_by Ground.argsSize a + Ground.argsSize b
  decreasing_by
    all_goals
      simp_wf
      try simp only [Ground.nodes]
      try simp only [Ground.argsSize]
      try simp only [Polarity.flip]
      omega
end

private theorem shapeRows_exact_at {n : Nat} (budget : Nat) :
    (∀ (a : Ty (Fin n) .producer) (b : Ty (Fin n) .demand),
      Ground.nodes a + Ground.nodes b < budget → ExactRows (compareRows a b) (Pair a b)) ∧
    (∀ (a : TyArgs (Fin n) .producer) (b : TyArgs (Fin n) .demand),
      Ground.argsSize a + Ground.argsSize b < budget →
      ExactRows (slotRows a b) (fun x => SlotPair (a.subst x) (b.subst x))) := by
  induction budget with
  | zero => exact ⟨fun _ _ h => by omega,fun _ _ h => by omega⟩
  | succ k ih =>
    have interStep (p : Ty (Fin n) .producer) (l r : Ty (Fin n) .demand)
        (size : Ground.nodes p + Ground.nodes (.inter l r) < k + 1) :
        ExactRows (mergeRows (compareRows p l) (compareRows p r)) (Pair p (.inter l r)) := by
      simp only [Ground.nodes] at size
      exact ((ih.1 p l (by omega)).merge (ih.1 p r (by omega))).as
        (fun x => (inter_pair (p.subst x) (l.subst x) (r.subst x)).symm)
    constructor
    · intro a b size
      rw [compareRows.eq_def]
      cases read : readRow (.accepts a b) with
      | some r =>
        have meaning := readRow_eq read
        exact (ExactRows.row r).as (fun x => by rw [meaning]; rfl)
      | none =>
        cases a
        case union l r =>
          have hl := ih.1 l b (by simp only [Ground.nodes] at size; omega)
          have hr := ih.1 r b (by simp only [Ground.nodes] at size; omega)
          exact (hl.merge hr).as (fun x => (union_pair (l.subst x) (r.subst x) (b.subst x)).symm)
        all_goals cases b
        all_goals try exact ExactRows.absent
        case arrow.arrow a b c d =>
          change 1 + Ground.nodes (p := .demand) a + Ground.nodes b +
            (1 + Ground.nodes (p := .producer) c + Ground.nodes d) < k + 1 at size
          have down : Ground.nodes (p := .producer) c + Ground.nodes (p := .demand) a < k := by omega
          have hin := ih.1 c a down
          have hout := ih.1 b d (by omega)
          exact (hin.merge hout).as
            (fun x => (arrow_pair (a.subst x) (b.subst x) (c.subst x) (d.subst x)).symm)
        case tycon.tycon f a g b =>
          by_cases eq : f = g ∧ a.modes = b.modes
          · have head := eq.1
            subst g
            change ExactRows (if f = f ∧ a.modes = b.modes then slotRows a b else
              some [.closed .int .bool]) (Pair (.tycon f a) (.tycon f b))
            rw [ite_eq_left eq]
            exact (ih.2 a b (by simp only [Ground.nodes] at size; omega)).as
              (fun x => (applied_pair f (a.subst x) (b.subst x)).symm)
          · change ExactRows (if f = g ∧ a.modes = b.modes then slotRows a b else
              some [.closed .int .bool]) (Pair (.tycon f a) (.tycon g b))
            rw [ite_eq_right eq]
            exact mismatched_head f g a b eq
        all_goals exact interStep _ _ _ size
    · intro a b size
      rw [slotRows.eq_def]
      cases a <;> cases b <;> try exact ExactRows.absent
      case nil.nil => exact ExactRows.empty (fun _ => ⟨trivial,trivial,rfl,Applied.nil_holds _⟩)
      case cov.cov a as b bs =>
        simp only [Ground.argsSize] at size
        exact ((ih.1 a b (by omega)).merge (ih.2 as bs (by omega))).as
          (fun x => (cov_pair (a.subst x) (b.subst x) (as.subst x) (bs.subst x)).symm)
      case contra.contra a as b bs =>
        change 1 + Ground.nodes (p := .demand) a + Ground.argsSize as +
          (1 + Ground.nodes (p := .producer) b + Ground.argsSize bs) < k + 1 at size
        have down : Ground.nodes (p := .producer) b + Ground.nodes (p := .demand) a < k := by omega
        exact ((ih.1 b a down).merge (ih.2 as bs (by omega))).as
          (fun x => (contra_pair (a.subst x) (b.subst x) (as.subst x) (bs.subst x)).symm)
      case inv.inv a b as c d bs =>
        simp only [Ground.argsSize] at size
        exact (((ih.1 a b (by omega)).merge (ih.1 c d (by omega))).merge
          (((ih.1 a d (by omega)).merge (ih.1 c b (by omega))).merge (ih.2 as bs (by omega)))).as
          (fun x => (inv_pair (a.subst x) (c.subst x) (b.subst x) (d.subst x)
            (as.subst x) (bs.subst x)).symm)
      case unused.unused as bs =>
        exact (ih.2 as bs (by simp only [Ground.argsSize] at size; omega)).as
          (fun x => (unused_pair (as.subst x) (bs.subst x)).symm)

private theorem compareRows_exact {n : Nat} (a : Ty (Fin n) .producer) (b : Ty (Fin n) .demand) :
    ExactRows (compareRows a b) (Pair a b) :=
  (shapeRows_exact_at (Ground.nodes a + Ground.nodes b + 1)).1 a b (by omega)

#print axioms compareRows
#print axioms compareRows_exact

private theorem valid_pos_eq {n : Nat} (a : Ty (Fin n) .producer) (x : Assignment n) :
    Accepts CastTable.empty (a.subst x) .any ↔ (a.subst x).Valid :=
  ⟨fun h => h.1,fun h => ⟨h,trivial,Ground.type_any _ _⟩⟩

private theorem valid_neg_eq {n : Nat} (a : Ty (Fin n) .demand) (x : Assignment n) :
    Accepts CastTable.empty .never (a.subst x) ↔ (a.subst x).Valid :=
  ⟨fun h => h.2.1,fun h => ⟨trivial,h,Ground.type_never _ _⟩⟩

private theorem interval_valid_pair (lo : MonoTy) (hi : Demand) {tail : Prop} :
    Accepts CastTable.empty lo hi ∧ tail ↔ lo.Valid ∧ hi.Valid ∧ AllGuarantees lo hi ∧ tail := by
  constructor
  · rintro ⟨ok,last⟩
    exact ⟨ok.1,ok.2.1,(Ground.closed_polar_all_iff _ _).mp ok.2.2,last⟩
  · rintro ⟨low,high,all,last⟩
    exact ⟨⟨low,high,all _⟩,last⟩

mutual
  private def typeValidityRows {n : Nat} : {p : Polarity} → Ty (Fin n) p → Option (List (Row n))
    | .producer,.param i => some [.upper i .any]
    | .demand,.param i => some [.lower .never i]
    | _,.arrow a b => mergeRows (typeValidityRows a) (typeValidityRows b)
    | _,.union a b => mergeRows (typeValidityRows a) (typeValidityRows b)
    | _,.inter a b => mergeRows (typeValidityRows a) (typeValidityRows b)
    | _,.tycon _ as => slotValidityRows as
    | _,.record fs => fieldValidityRows fs
    | _,.any | _,.never | _,.int | _,.bool | _,.unit => some []

  private def slotValidityRows {n : Nat} : {p : Polarity} → TyArgs (Fin n) p → Option (List (Row n))
    | _,.nil => some []
    | _,.cov a as => mergeRows (typeValidityRows a) (slotValidityRows as)
    | _,.contra a as => mergeRows (typeValidityRows a) (slotValidityRows as)
    | _,.inv lo hi as => mergeRows (compareRows lo hi) (slotValidityRows as)
    | _,.unused as => slotValidityRows as

  private def fieldValidityRows {n : Nat} : {p : Polarity} → RecordTy (Fin n) p → Option (List (Row n))
    | _,.nil => some []
    | _,.cons _ a fs => mergeRows (typeValidityRows a) (fieldValidityRows fs)
end

private theorem validityRows_exact_at {n : Nat} (budget : Nat) :
    (∀ {p : Polarity} (t : Ty (Fin n) p), Ground.nodes t < budget →
      ExactRows (typeValidityRows t) (fun x => (t.subst x).Valid)) ∧
    (∀ {p : Polarity} (s : TyArgs (Fin n) p), Ground.argsSize s < budget →
      ExactRows (slotValidityRows s) (fun x => (s.subst x).Valid)) ∧
    (∀ {p : Polarity} (fs : RecordTy (Fin n) p), Ground.fieldsSize fs < budget →
      ExactRows (fieldValidityRows fs) (fun x => (fs.subst x).Valid)) := by
  induction budget with
  | zero => exact ⟨fun _ h => by omega,fun _ h => by omega,fun _ h => by omega⟩
  | succ k ih =>
    obtain ⟨types,slots,fields⟩ := ih
    refine ⟨?_,?_,?_⟩
    · intro p t size
      cases t
      case param i =>
        cases p
        · simpa only [typeValidityRows] using (ExactRows.row (.upper i .any)).as (valid_pos_eq (.param i))
        · simpa only [typeValidityRows] using (ExactRows.row (.lower .never i)).as (valid_neg_eq (.param i))
      all_goals simp only [typeValidityRows]
      case arrow a b =>
        simp only [Ground.nodes,Polarity.flip] at size
        exact (types a (by try simp only [Polarity.flip]; omega)).merge (types b (by omega))
      case union a b =>
        simp only [Ground.nodes] at size
        exact (types a (by omega)).merge (types b (by omega))
      case inter a b =>
        simp only [Ground.nodes] at size
        exact (types a (by omega)).merge (types b (by omega))
      case tycon _ as => exact slots as (by simp only [Ground.nodes] at size; omega)
      case record fs => exact fields fs (by simp only [Ground.nodes] at size; omega)
      all_goals exact ExactRows.empty (fun _ => trivial)
    · intro p s size
      cases s <;> simp only [slotValidityRows]
      case nil => exact ExactRows.empty (fun _ => trivial)
      case cov a as =>
        simp only [Ground.argsSize] at size
        exact (types a (by omega)).merge (slots as (by omega))
      case contra a as =>
        simp only [Ground.argsSize] at size
        exact (types a (by omega)).merge (slots as (by omega))
      case unused as => exact slots as (by simp only [Ground.argsSize] at size; omega)
      case inv lo hi as =>
        exact ((compareRows_exact lo hi).merge (slots as (by simp only [Ground.argsSize] at size; omega))).as
          (fun x => interval_valid_pair (lo.subst x) (hi.subst x))
    · intro p fs size
      cases fs <;> simp only [fieldValidityRows]
      case nil => exact ExactRows.empty (fun _ => trivial)
      case cons _ a tail =>
        simp only [Ground.fieldsSize] at size
        exact (types a (by omega)).merge (fields tail (by omega))

private theorem typeValidityRows_exact {n : Nat} {p : Polarity} (t : Ty (Fin n) p) :
    ExactRows (typeValidityRows t) (fun x => (t.subst x).Valid) :=
  (validityRows_exact_at (Ground.nodes t + 1)).1 t (by omega)


private def openRecordKeys {n : Nat} {p : Polarity} : RecordTy (Fin n) p → List Nat
  | .nil => []
  | .cons key _ tail => key :: openRecordKeys tail

private theorem key_from_lookup {n : Nat} {p : Polarity} (fs : RecordTy (Fin n) p)
    (key : Nat) (t : Ty (Fin n) p) (got : Ground.requiredField key fs = some t) :
    key ∈ openRecordKeys fs := by
  induction fs using RecordTy.rec (motive_1 := fun _ _ => True) (motive_2 := fun _ _ => True)
  all_goals try exact True.intro
  all_goals try contradiction
  case cons k field tail _ ih =>
    by_cases h : k = key
    · subst k
      exact List.Mem.head _
    · exact List.Mem.tail _ (ih t (by simpa [Ground.requiredField,Ne.symm h] using got))

private theorem visibleField_subst {n : Nat} {p : Polarity} (fs : RecordTy (Fin n) p)
    (key : Nat) (x : Assignment n) :
    Ground.fieldAt (fs.subst x) key = (Ground.requiredField key fs).map (fun t => t.subst x) := by
  induction fs using RecordTy.rec (motive_1 := fun _ _ => True) (motive_2 := fun _ _ => True)
  all_goals try exact True.intro
  case nil => rfl
  case cons k field tail _ ih =>
    by_cases h : k = key
    · subst k
      simp [Ground.fieldAt,Ground.requiredField,RecordTy.subst]
    · simp only [Ground.fieldAt,Ground.requiredField,RecordTy.subst,ite_eq_right h,
        ite_eq_right (Ne.symm h),ih]

private theorem closedField_valid {p : Polarity} (fs : RecordTy Empty p)
    (key : Nat) (t : Ty Empty p) (valid : fs.Valid) (find : Ground.fieldAt fs key = some t) :
    t.Valid := by
  induction fs using RecordTy.rec (motive_1 := fun _ _ => True) (motive_2 := fun _ _ => True)
  all_goals try exact True.intro
  all_goals try contradiction
  case cons k field tail _ ih =>
    by_cases h : k = key
    · have identity : field = t := by simpa [Ground.fieldAt,h] using find
      exact identity ▸ valid.1
    · exact ih t valid.2 (by simpa [Ground.fieldAt,h] using find)

private def FieldPair {n : Nat} (a : RecordTy (Fin n) .producer) (b : RecordTy (Fin n) .demand)
    (key : Nat) (x : Assignment n) : Prop :=
  ∀ want, Ground.fieldAt (b.subst x) key = some want →
    ∃ haveType, Ground.fieldAt (a.subst x) key = some haveType ∧ Accepts CastTable.empty haveType want

private theorem fieldPair_found {n : Nat}
    (a : RecordTy (Fin n) .producer) (b : RecordTy (Fin n) .demand) (key : Nat)
    {p : Ty (Fin n) .producer} {d : Ty (Fin n) .demand}
    (found : Ground.requiredField key a = some p) (need : Ground.requiredField key b = some d)
    (x : Assignment n) : Pair p d x ↔ FieldPair a b key x := by
  unfold FieldPair
  rw [visibleField_subst b key x,need,visibleField_subst a key x,found]
  simp

/-- Traverse the finite requested labels; always query original
first-written lookup. A shadowed field is not a second requirement,
but the record's separate validity pass still checks it. -/
private def visibleRecordRows {n : Nat}
    (read : Ty (Fin n) .producer → Ty (Fin n) .demand → Option (List (Row n)))
    (a : RecordTy (Fin n) .producer)
    (b : RecordTy (Fin n) .demand) : List Nat → Option (List (Row n))
  | [] => some []
  | key::rest =>
    match Ground.requiredField key b with
    | none => visibleRecordRows read a b rest
    | some need =>
      match Ground.requiredField key a with
      | none => some [.closed .int .bool]
      | some found => mergeRows (read found need) (visibleRecordRows read a b rest)


private theorem visibleRecordRows_exact {n : Nat}
    (read : Ty (Fin n) .producer → Ty (Fin n) .demand → Option (List (Row n)))
    (a : RecordTy (Fin n) .producer) (b : RecordTy (Fin n) .demand)
    (tested : ∀ key p d, Ground.requiredField key a = some p →
      Ground.requiredField key b = some d → ExactRows (read p d) (Pair p d))
    (keys : List Nat) :
    ExactRows (visibleRecordRows read a b keys) (fun x => ∀ k ∈ keys, FieldPair a b k x) := by
  induction keys with
  | nil => exact ExactRows.empty (fun _ _ m => by cases m)
  | cons key rest ih =>
    simp only [visibleRecordRows]
    cases want : Ground.requiredField key b with
    | none =>
      exact ih.as fun x =>
        ⟨fun all k mem => by
          rcases List.mem_cons.mp mem with rfl | tail
          · intro _ probe
            rw [visibleField_subst, want] at probe
            contradiction
          · exact all k tail,
         fun all k mem => all k (.tail _ mem)⟩
    | some d =>
      cases haveField : Ground.requiredField key a with
      | none =>
        apply ExactRows.impossible
        intro x asked
        have required : Ground.fieldAt (b.subst x) key = some (d.subst x) := by
          simp [visibleField_subst,want]
        obtain ⟨_,fail,_⟩ := asked key (.head _) _ required
        rw [visibleField_subst,haveField] at fail
        contradiction
      | some p =>
        refine ((tested key p d haveField want).merge ih).as (fun x => ?_)
        rw [fieldPair_found a b key haveField want]
        constructor
        · rintro ⟨head,more⟩ key' mem
          rcases List.mem_cons.mp mem with rfl | inside
          · exact head
          · exact more key' inside
        · intro all
          exact ⟨all _ (.head _),fun k mem => all k (.tail _ mem)⟩

private def recordWidthRows {n : Nat}
    (read : Ty (Fin n) .producer → Ty (Fin n) .demand → Option (List (Row n)))
    (a : RecordTy (Fin n) .producer) (b : RecordTy (Fin n) .demand) :
    Option (List (Row n)) :=
  mergeRows (mergeRows (fieldValidityRows a) (fieldValidityRows b))
    (visibleRecordRows read a b (openRecordKeys b))

private theorem recordWidthRows_exact {n : Nat}
    (read : Ty (Fin n) .producer → Ty (Fin n) .demand → Option (List (Row n)))
    (a : RecordTy (Fin n) .producer) (b : RecordTy (Fin n) .demand)
    (tested : ∀ key p d, Ground.requiredField key a = some p →
      Ground.requiredField key b = some d → ExactRows (read p d) (Pair p d)) :
    ExactRows (recordWidthRows read a b) (Pair (.record a) (.record b)) := by
  have av := (validityRows_exact_at (Ground.fieldsSize a + 1)).2.2 a (by omega)
  have bv := (validityRows_exact_at (Ground.fieldsSize b + 1)).2.2 b (by omega)
  refine ((av.merge bv).merge (visibleRecordRows_exact read a b tested (openRecordKeys b))).as (fun x => ?_)
  constructor
  · rintro ⟨⟨va,vb⟩,obs⟩
    refine ⟨va,vb,(Ground.record_truth _ _ _).mpr ?_⟩
    intro key spec find
    have mem : key ∈ openRecordKeys b := by
      rw [visibleField_subst] at find
      obtain ⟨t,seen,_⟩ := Option.map_eq_some_iff.mp find
      exact key_from_lookup b key t seen
    obtain ⟨t,found,pass⟩ := obs key mem spec find
    exact ⟨t,found,pass.2.2⟩
  · rintro ⟨va,vb,obs⟩
    refine ⟨⟨va,vb⟩,fun key _ required seen => ?_⟩
    obtain ⟨got,lookup,fits⟩ := (Ground.record_truth _ _ _).mp obs key required seen
    exact ⟨got,lookup,closedField_valid _ key got va lookup,closedField_valid _ key required vb seen,fits⟩

#print axioms recordWidthRows
#print axioms recordWidthRows_exact

/-- First-written field types are strictly smaller than their record. -/
private theorem requiredField_size {n : Nat} {p : Polarity} (fs : RecordTy (Fin n) p)
    (key : Nat) (t : Ty (Fin n) p) (found : Ground.requiredField key fs = some t) :
    Ground.nodes t < Ground.fieldsSize fs := by
  induction fs using RecordTy.rec (motive_1 := fun _ _ => True) (motive_2 := fun _ _ => True)
  all_goals try exact True.intro
  all_goals try contradiction
  case cons name first remaining _ ih =>
    by_cases hit : name = key
    · subst name
      have same : first = t := by simpa [Ground.requiredField] using found
      subst t
      simp only [Ground.fieldsSize]
      omega
    · have hitRest : Ground.requiredField key remaining = some t := by
        simpa [Ground.requiredField,Ne.symm hit] using found
      have small := ih t hitRest
      simp only [Ground.fieldsSize]
      omega

/-- Use the same signed connective/record reader on the first-written
pair of field types, not just on the outside of an application. The
finite budget is derived from syntax size and is not a depth cutoff. -/
private def outerRowsFuel {n : Nat} : Nat → Ty (Fin n) .producer → Ty (Fin n) .demand →
    Option (List (Row n))
  | 0,_,_ => none
  | fuel+1,a,b =>
    match a,b with
    | .union l r,d => mergeRows (outerRowsFuel fuel l d) (outerRowsFuel fuel r d)
    | p,.inter l r => mergeRows (outerRowsFuel fuel p l) (outerRowsFuel fuel p r)
    | p,.any => typeValidityRows p
    | .never,d => typeValidityRows d
    | .record l,.record r => recordWidthRows (outerRowsFuel fuel) l r
    | p,d => compareRows p d

private def outerRows {n : Nat} (a : Ty (Fin n) .producer) (b : Ty (Fin n) .demand) :
    Option (List (Row n)) := outerRowsFuel (Ground.nodes a + Ground.nodes b + 1) a b

private theorem outerRows_exact_at {n : Nat} (budget : Nat) :
    ∀ (a : Ty (Fin n) .producer) (b : Ty (Fin n) .demand),
      Ground.nodes a + Ground.nodes b < budget → ExactRows (outerRowsFuel budget a b) (Pair a b) := by
  induction budget with
  | zero => exact fun _ _ bad => by omega
  | succ k ih =>
    have interStep (a : Ty (Fin n) .producer) (l r : Ty (Fin n) .demand)
        (size : Ground.nodes a + Ground.nodes (.inter l r) < k + 1) :
        ExactRows (mergeRows (outerRowsFuel k a l) (outerRowsFuel k a r)) (Pair a (.inter l r)) := by
      simp only [Ground.nodes] at size
      exact ((ih a l (by omega)).merge (ih a r (by omega))).as
        (fun x => (inter_pair (a.subst x) (l.subst x) (r.subst x)).symm)
    have recordStep (a : RecordTy (Fin n) .producer) (b : RecordTy (Fin n) .demand)
        (size : Ground.nodes (.record a) + Ground.nodes (.record b) < k+1) :
        ExactRows (recordWidthRows (outerRowsFuel k) a b) (Pair (.record a) (.record b)) := by
      apply recordWidthRows_exact
      intro key p d hp hd
      have ps := requiredField_size a key p hp
      have ds := requiredField_size b key d hd
      simp only [Ground.nodes] at size
      exact ih p d (by omega)
    intro a b size
    rw [outerRowsFuel.eq_def]
    cases a
    case union l r =>
      simp only [Ground.nodes] at size
      exact ((ih l b (by omega)).merge (ih r b (by omega))).as
        (fun x => (union_pair (l.subst x) (r.subst x) (b.subst x)).symm)
    all_goals cases b
    all_goals first
      | exact (typeValidityRows_exact _).as (fun x => (valid_pos_eq _ x).symm)
      | exact (typeValidityRows_exact _).as (fun x => (valid_neg_eq _ x).symm)
      | exact recordStep _ _ size
      | exact compareRows_exact _ _
      | exact interStep _ _ _ size

private theorem outerRows_exact {n : Nat} (a : Ty (Fin n) .producer) (b : Ty (Fin n) .demand) :
    ExactRows (outerRows a b) (Pair a b) :=
  outerRows_exact_at (Ground.nodes a + Ground.nodes b + 1) a b (by omega)


private def boundRows {n : Nat} (b : Bound (Fin n)) : Option (List (Row n)) :=
  match b with
  | .accepts a b => outerRows a b
  | .within i a b => (readRow (.within i a b)).map fun r => [r]
  | .subtype _ _ => none

private theorem boundRows_exact {n : Nat} (b : Bound (Fin n)) :
    ExactRows (boundRows b) (fun x => Centers.Holds x b) := by
  cases b with
  | subtype => exact ExactRows.absent
  | within i l u =>
    simp only [boundRows]
    cases parsed : readRow (.within i l u) with
    | none => exact ExactRows.absent
    | some r =>
      have raw := readRow_eq parsed
      exact (ExactRows.row r).as (fun _ => by rw [raw])
  | accepts a b => exact outerRows_exact a b

#print axioms outerRows_exact

private def listRows {n : Nat} : List (Bound (Fin n)) → Option (List (Row n))
  | [] => some []
  | b::bs => mergeRows (boundRows b) (listRows bs)

private theorem listRows_exact {n : Nat} (bs : List (Bound (Fin n))) :
    ExactRows (listRows bs) (fun x => ∀ b ∈ bs, Centers.Holds x b) := by
  induction bs with
  | nil => exact ExactRows.empty (fun _ _ h => by simp at h)
  | cons b rest ih =>
    exact ((boundRows_exact b).merge ih).as fun _ => by
      constructor
      · rintro ⟨head,more⟩ r mem
        rcases List.mem_cons.mp mem with rfl | inRest
        · exact head
        · exact more r inRest
      · intro all
        exact ⟨all _ (.head _),fun r mem => all r (.tail _ mem)⟩

private theorem listRows_supported {n : Nat} (bs : List (Bound (Fin n))) {rs : List (Row n)}
    (got : listRows bs = some rs) : ∀ b ∈ bs, Ground.supported b := by
  induction bs generalizing rs with
  | nil => intro _ h; cases h
  | cons a tail ih =>
    obtain ⟨_,recognized,more⟩ := Option.bind_eq_some_iff.mp got
    obtain ⟨other,read,_⟩ := Option.bind_eq_some_iff.mp more
    intro b mem
    rcases List.mem_cons.mp mem with rfl | back
    · cases b <;> first | contradiction | trivial
    · exact ih (rs := other) read b back


private theorem cached_paths {n : Nat} (edges : List (Fin n × Fin n)) (i j : Fin n) :
    Ground.Reaches (Ground.cachedSuccessors edges) i j ↔
      Ground.Reaches (Ground.successors edges) i j := by
  constructor
  · intro path
    induction path with
    | self => exact .self
    | step _ edge ih => exact .step ih ((Ground.cachedSuccessors_exact _ _ _).mp edge)
  · intro path
    induction path with
    | self => exact .self
    | step _ edge ih => exact .step ih ((Ground.cachedSuccessors_exact _ _ _).mpr edge)

private def compiledChoices {n : Nat} (rows : List (Row n)) : Vector (Option Upper) n :=
  let edges := Ground.bareEdges (rows.map Row.bound)
  let successors := Ground.cachedSuccessors edges
  let caps := Vector.ofFn (uppers rows)
  Vector.ofFn fun i =>
    let missing := Ground.remainder successors (List.finRange n) [i]
    chooseCaps ((List.finRange n).flatMap fun j =>
      if Ground.hasName missing j then [] else caps[j.val])

private theorem compiledChoices_exact {n : Nat} (rows : List (Row n)) (i : Fin n) :
    (compiledChoices rows)[i.val] = chosen rows i := by
  let edges := Ground.bareEdges (rows.map Row.bound)
  let hidden := fun go => Ground.remainder go (List.finRange n) [i]
  have absent (j : Fin n) : j ∉ hidden (Ground.cachedSuccessors edges) ↔
      j ∉ hidden (Ground.successors edges) :=
    (Ground.remainder_exact _ _ _).trans ((cached_paths edges i j).trans
      (Ground.remainder_exact _ _ _).symm)
  have same (j : Fin n) :
      Ground.hasName (hidden (Ground.cachedSuccessors edges)) j =
        Ground.hasName (hidden (Ground.successors edges)) j := by
    apply Bool.eq_iff_iff.mpr
    simp only [Ground.hasName_iff]
    constructor
    · exact fun h => Classical.byContradiction fun no => (absent j).mpr no h
    · exact fun h => Classical.byContradiction fun no => (absent j).mp no h
  unfold compiledChoices chosen reachable
  simp only [Vector.getElem_ofFn]
  change chooseCaps ((List.finRange n).flatMap (fun j =>
    if Ground.hasName (hidden (Ground.cachedSuccessors edges)) j then [] else uppers rows j)) =
      chooseCaps ((List.finRange n).flatMap (fun j =>
    if Ground.hasName (hidden (Ground.successors edges)) j then [] else uppers rows j))
  simp only [same]

/-- At runtime, compile the graph and each name's selected upper type
once. The original solver's observation condition is unchanged. -/
private def compiledSolver (s : Scheme) (r : List (Row s.parameters)) : Option Bool :=
  let vec := compiledChoices r
  if (List.finRange s.parameters).all (fun i => vec[i.val].isSome) then
    some (Ground.verifyWitness s (Ground.cachedAssignment fun i => vec[i.val].getD .any))
  else none

private theorem compiledSolver_exact (s : Scheme) (r : List (Row s.parameters)) :
    compiledSolver s r =
      (if allChosen r then some (Ground.verifyWitness s (assignment r)) else none) := by
  simp only [compiledSolver,compiledChoices_exact,allChosen,assignment]
  rfl

#print axioms compiledSolver
#print axioms compiledSolver_exact

/-- Some is a decision about the original scheme, including the
output's own well-formedness. None means a comparison could not be
read, not that the constraints lack a solution. -/
private def solveScheme (s : Scheme) : Option Bool :=
  (mergeRows (listRows s.bounds) (typeValidityRows s.body)).bind
    (compiledSolver s)

private theorem solveScheme_exact (s : Scheme) (a : Bool) (got : solveScheme s = some a) :
    a = true ↔ ∃ t, s.Instance t := by
  obtain ⟨plan,read,answer⟩ := Option.bind_eq_some_iff.mp got
  change compiledSolver s plan = some a at answer
  rw [compiledSolver_exact] at answer
  have ready : allChosen plan = true := by
    cases eq : allChosen plan <;> simp [eq] at answer ⊢
  have result : Ground.verifyWitness s (assignment plan) = a := by simpa [ready] using answer
  subst a
  let z := assignment plan
  have coh := assignment_coherent plan
  have readSpec := (listRows_exact s.bounds).merge (typeValidityRows_exact s.body) plan read
  obtain ⟨_,bounds,_⟩ := Option.bind_eq_some_iff.mp read
  constructor
  · exact fun yes => ⟨_,Ground.verified_instance s z coh yes⟩
  · rintro ⟨t,v,x,h,rows,eq⟩
    have original : AllRows plan x :=
      (readSpec x).mpr ⟨(fun b mem => by cases b <;> exact rows _ mem),eq.symm ▸ v⟩
    have good := (readSpec z).mp (assignment_preserves plan ready x h original)
    apply Bool.and_eq_true_iff.mpr
    refine ⟨(Ground.valid_iff _).mpr good.2,List.all_eq_true.mpr ?_⟩
    intro b seen
    exact (Ground.supported_check_iff z b (listRows_supported _ bounds b seen)).mpr (good.1 b seen)

#print axioms solveScheme
#print axioms solveScheme_exact

end PrimitiveCase

/-!
The case-local telescope embeds into (rather than replacing) the source
scheme. A formal can either be a shared source name or a fixed
closed annotation. A single case can use both kinds of invariant slots.
-/

private inductive SymbolicSlot (n : Nat) where
  | name (i : Fin n)
  | fixed (a : ClosedCaseTy)

private def SymbolicSlot.view {n : Nat} : SymbolicSlot n → (p : Polarity) → Ty (Fin n) p
  | .name i, _ => .param i
  | .fixed a, p => reopenGround ((a.toTy p).subst (Ground.anyAssignment 0))

private abbrev SymbolicSlot.at {n : Nat} (slot : SymbolicSlot n) (x : Assignment n)
    (p : Polarity) : Ty Empty p := (slot.view p).subst x

private theorem SymbolicSlot.coherent_at {n : Nat} (slot : SymbolicSlot n)
    (x : Assignment n) (h : Coherent x) :
    (slot.at x .demand).Valid ∧ (slot.at x .producer).Valid ∧
      ∀ c, Guarantees c (slot.at x .demand) (slot.at x .producer) := by
  cases slot with
  | name i => exact h i
  | fixed a =>
    obtain ⟨vp,vd,two⟩ := Ground.closed_annotation_mirrored a
    change ((reopenGround ((a.toTy .demand).subst (Ground.anyAssignment 0))).subst x).Valid ∧
      ((reopenGround ((a.toTy .producer).subst (Ground.anyAssignment 0))).subst x).Valid ∧ _
    simp only [SymbolicSlot.at,SymbolicSlot.view,reopenGround_subst]
    exact ⟨vd,vp,fun c n q => (two c n q).mp⟩

private def rawSlotSpine {n : Nat} (p : Polarity) : List (SymbolicSlot n) → TyArgs (Fin n) p
  | [] => .nil
  | head :: tail => .inv (head.view .producer) (head.view .demand) (rawSlotSpine p tail)

private def resolvedSlotSpine {n : Nat} (p : Polarity) (x : Assignment n) :
    List (SymbolicSlot n) → TyArgs Empty p
  | [] => .nil
  | head :: tail => .inv (head.at x .producer) (head.at x .demand) (resolvedSlotSpine p x tail)

private theorem rawSlotSpine_subst {n : Nat} (p : Polarity) (x : Assignment n) (slots : List (SymbolicSlot n)) :
    (rawSlotSpine p slots).subst x = resolvedSlotSpine p x slots := by
  induction slots with
  | nil => rfl
  | cons head tail ih =>
    change TyArgs.inv _ _ ((rawSlotSpine p tail).subst x) = _
    rw [ih]
    rfl

private def readBareSymbolicSlot {n : Nat} : Ty (Fin n) .producer → Ty (Fin n) .demand → Option (SymbolicSlot n)
  | .param i, .param j => if i = j then some (.name i) else none
  | _, _ => none

private def readRawSlot {n : Nat} (lo : Ty (Fin n) .producer) (hi : Ty (Fin n) .demand) :
    Option (SymbolicSlot n) :=
  (readBareSymbolicSlot lo hi).orElse (fun _ => (readGroundSlot lo hi).map SymbolicSlot.fixed)

private theorem readGroundSlot_raw {n : Nat} (lo : Ty (Fin n) .producer) (hi : Ty (Fin n) .demand)
    (a : ClosedCaseTy) (got : readGroundSlot lo hi = some a) :
    lo = reopenGround (payloadType a) ∧ hi = reopenGround (negative (Ground.anyAssignment 0) a) := by
  obtain ⟨chosen,_,proper⟩ := Option.bind_eq_some_iff.mp got
  split at proper
  · rename_i two
    cases Option.some.inj proper
    exact two
  · contradiction

private theorem readBareSymbolicSlot_eq {n : Nat} (lo : Ty (Fin n) .producer) (hi : Ty (Fin n) .demand)
    (slot : SymbolicSlot n) (got : readBareSymbolicSlot lo hi = some slot) :
    lo = slot.view .producer ∧ hi = slot.view .demand := by
  cases lo <;> try contradiction
  case param i =>
    cases hi <;> try contradiction
    case param j =>
      change (if i = j then some (.name i) else none) = some slot at got
      split at got
      · rename_i eq
        subst j
        cases Option.some.inj got
        exact ⟨rfl,rfl⟩
      · contradiction

private theorem readRawSlot_eq {n : Nat} (lo : Ty (Fin n) .producer) (hi : Ty (Fin n) .demand)
    (slot : SymbolicSlot n) (got : readRawSlot lo hi = some slot) :
    lo = slot.view .producer ∧ hi = slot.view .demand := by
  cases bares : readBareSymbolicSlot lo hi with
  | some named =>
    have eq : named = slot := by simpa [readRawSlot,bares] using got
    subst named
    exact readBareSymbolicSlot_eq lo hi slot bares
  | none =>
    have selected : (readGroundSlot lo hi).map SymbolicSlot.fixed = some slot := by
      simpa [readRawSlot,bares] using got
    obtain ⟨a,read,eq⟩ := Option.map_eq_some_iff.mp selected
    cases eq
    exact readGroundSlot_raw lo hi a read

private def readRawSpine {n : Nat} {p : Polarity} : TyArgs (Fin n) p → Option (List (SymbolicSlot n))
  | .nil => some []
  | .inv lo hi rest => do
    let slot ← readRawSlot lo hi
    let tail ← readRawSpine rest
    some (slot :: tail)
  | _ => none
termination_by structural args => args

private theorem readRawSpine_eq {n : Nat} {p : Polarity} (args : TyArgs (Fin n) p)
    {slots : List (SymbolicSlot n)} (read : readRawSpine args = some slots) :
    args = rawSlotSpine p slots := by
  induction args using TyArgs.rec
    (motive_1 := fun _ _ => True) (motive_3 := fun _ _ => True) generalizing slots
  all_goals try exact True.intro
  all_goals try contradiction
  case nil =>
    cases Option.some.inj read
    rfl
  case inv lo hi rest _ _ ih =>
    obtain ⟨slot,found,after⟩ := Option.bind_eq_some_iff.mp read
    obtain ⟨remaining,next,chosen⟩ := Option.bind_eq_some_iff.mp after
    cases Option.some.inj chosen
    obtain ⟨low,high⟩ := readRawSlot_eq lo hi slot found
    change TyArgs.inv lo hi rest = TyArgs.inv (slot.view .producer) (slot.view .demand) (rawSlotSpine _ remaining)
    rw [low,high,ih next]

private structure SymbolicHead (s : Scheme) where
  family : Nat
  slots : List (SymbolicSlot s.parameters)
  nonempty : slots ≠ []
  source : s.body = .tycon family (rawSlotSpine .producer slots)

private def readSymbolicHead (s : Scheme) : Option (SymbolicHead s) :=
  match h : s.body with
  | .tycon family args =>
    match got : readRawSpine args with
    | none => none
    | some slots =>
      if ne : slots ≠ [] then some ⟨family,slots,ne,h.trans (congrArg (Ty.tycon family) (readRawSpine_eq args got))⟩
      else none
  | _ => none

private def SymbolicHead.modes {s : Scheme} (h : SymbolicHead s) : List Variance :=
  List.replicate h.slots.length .invariant

private def SymbolicHead.slot {s : Scheme} (h : SymbolicHead s) (decl : EnumDecl)
    (modes : decl.modes = h.modes) (i : Fin decl.modes.length) : SymbolicSlot s.parameters :=
  h.slots.get (i.cast (by rw [modes,SymbolicHead.modes,List.length_replicate]))

private abbrev SymbolicHead.assign {s : Scheme} (h : SymbolicHead s) (decl : EnumDecl)
    (modes : decl.modes = h.modes) (x : Assignment s.parameters) : Assignment decl.modes.length :=
  fun p i => (h.slot decl modes i).at x p

private abbrev SymbolicHead.embed {s : Scheme} (h : SymbolicHead s) (decl : EnumDecl)
    (modes : decl.modes = h.modes) : (p : Polarity) → Fin decl.modes.length → Ty (Fin s.parameters) p :=
  fun p i => (h.slot decl modes i).view p

private def SymbolicHead.keep {s : Scheme} (h : SymbolicHead s) : Bound (Fin s.parameters) :=
  .accepts s.body (.tycon h.family (rawSlotSpine .demand h.slots))

private theorem finRange_slots {s : Scheme} (h : SymbolicHead s) (decl : EnumDecl)
    (modes : decl.modes = h.modes) :
    (List.finRange decl.modes.length).map (h.slot decl modes) = h.slots := by
  have len : decl.modes.length = h.slots.length := by rw [modes,SymbolicHead.modes,List.length_replicate]
  have castList (a b : Nat) (eq : a = b) (g : Fin b → SymbolicSlot s.parameters) :
      (List.ofFn fun i : Fin a => g (i.cast eq)) = List.ofFn g := by cases eq; rfl
  rw [List.finRange,List.map_ofFn]
  change (List.ofFn fun i : Fin decl.modes.length => h.slots.get (i.cast len)) = h.slots
  rw [castList _ _ len]
  exact List.ofFn_getElem

private theorem indexedSpine_resolved {n m : Nat} (p : Polarity) (x : Assignment n) (f : Fin m → SymbolicSlot n)
    (names : List (Fin m)) :
    indexedSpine p (fun q j => (f j).at x q) names = resolvedSlotSpine p x (names.map f) := by
  induction names with
  | nil => rfl
  | cons i rest ih =>
    change TyArgs.inv _ _ (indexedSpine p (fun q j => (f j).at x q) rest) =
      TyArgs.inv _ _ (resolvedSlotSpine p x (rest.map f))
    rw [ih]

private theorem symbolic_result {s : Scheme} (h : SymbolicHead s) (decl : EnumDecl)
    (modes : decl.modes = h.modes) (x : Assignment s.parameters) (p : Polarity) :
    ((decl.result h.family).toTy p).subst (h.assign decl modes x) =
      .tycon h.family (resolvedSlotSpine p x h.slots) := by
  have all (i : Fin decl.modes.length) : decl.modes.get i = .invariant := by
    have member : decl.modes.get i ∈ h.modes :=
      Eq.mp (congrArg (fun ms => decl.modes.get i ∈ ms) modes) (decl.modes.get_mem i)
    exact (List.mem_replicate.mp member).2
  rw [result_all_invariant decl all]
  change Ty.tycon h.family (indexedSpine p (fun q j => (h.slot decl modes j).at x q)
    (List.finRange decl.modes.length)) = _
  rw [indexedSpine_resolved,finRange_slots h decl modes]

private theorem SymbolicSlot.mirror_at {n : Nat} (slot : SymbolicSlot n) (x : Assignment n)
    (coh : Coherent x) (vp : (slot.at x .producer).Valid) (vd : (slot.at x .demand).Valid)
    (forward : ∀ c, Guarantees c (slot.at x .producer) (slot.at x .demand)) :
    Mirrored (slot.at x .producer) (slot.at x .demand) :=
  ⟨vp,vd,fun c n q => ⟨(slot.coherent_at x coh).2.2 c n q,forward c n q⟩⟩

private theorem symbolic_args_mirror {n : Nat} (x : Assignment n) (coh : Coherent x)
    (slots : List (SymbolicSlot n)) (valid : (resolvedSlotSpine .producer x slots).Valid) :
    ArgsMirrored (resolvedSlotSpine .producer x slots) (resolvedSlotSpine .demand x slots) := by
  induction slots with
  | nil =>
    refine ⟨trivial,trivial,rfl,?_⟩
    intro tab depth idx test
    cases depth <;> cases idx <;> cases test <;> rfl
  | cons slot tail ih =>
    exact invMirrored (slot.mirror_at x coh valid.1 valid.2.1 valid.2.2.1) (ih valid.2.2.2)

private theorem symbolic_slot_mirror {n : Nat} (x : Assignment n) (coh : Coherent x)
    (slots : List (SymbolicSlot n)) (valid : (resolvedSlotSpine .producer x slots).Valid) :
    ∀ slot ∈ slots, Mirrored (slot.at x .producer) (slot.at x .demand) := by
  induction slots with
  | nil => simp
  | cons a rest ih =>
    intro i mem
    rcases List.mem_cons.mp mem with eq | remaining
    · subst i
      exact a.mirror_at x coh valid.1 valid.2.1 valid.2.2.1
    · exact ih valid.2.2.2 i remaining

private theorem SymbolicHead.scoped_coherent {s : Scheme} (h : SymbolicHead s) (decl : EnumDecl)
    (modes : decl.modes = h.modes) (x : Assignment s.parameters) (coh : Coherent x) :
    Coherent (h.assign decl modes x) := fun j => (h.slot decl modes j).coherent_at x coh

private theorem SymbolicHead.scoped_mirror {s : Scheme} (h : SymbolicHead s) (decl : EnumDecl)
    (modes : decl.modes = h.modes) (x : Assignment s.parameters) (coh : Coherent x)
    (valid : (resolvedSlotSpine .producer x h.slots).Valid) :
    ∀ j, Mirrored (h.assign decl modes x .producer j) (h.assign decl modes x .demand j) := by
  intro j
  exact symbolic_slot_mirror x coh h.slots valid _ (h.slots.get_mem _)

private theorem SymbolicHead.src_view {s : Scheme} (h : SymbolicHead s) (x : Assignment s.parameters) :
    s.body.subst x = .tycon h.family (resolvedSlotSpine .producer x h.slots) := by
  rw [h.source]
  change Ty.tycon h.family ((rawSlotSpine .producer h.slots).subst x) = _
  rw [rawSlotSpine_subst]

/-- The new returned body may not itself mention the source enum. Its
self-demand preserves precisely the old output's validity, for each
shared assignment, even when its spine contains fixed points. -/
private theorem SymbolicHead.keep_iff {s : Scheme} (h : SymbolicHead s) (x : Assignment s.parameters)
    (coh : Coherent x) : Centers.Holds x h.keep ↔ (s.body.subst x).Valid := by
  change Accepts CastTable.empty (s.body.subst x)
      ((Ty.tycon h.family (rawSlotSpine .demand h.slots)).subst x) ↔ _
  rw [h.src_view]
  change Accepts CastTable.empty (.tycon h.family (resolvedSlotSpine .producer x h.slots))
      (.tycon h.family ((rawSlotSpine .demand h.slots).subst x)) ↔ _
  rw [rawSlotSpine_subst]
  constructor
  · exact fun check => check.1
  · intro valid
    have both := appliedMirrored h.family (symbolic_args_mirror x coh h.slots valid)
    exact ⟨both.1,both.2.1,fun n q seen => (both.2.2 CastTable.empty n q).mpr seen⟩


private def sameDemandRow {n : Nat} : Bound (Fin n) → Bound (Fin n) → Bool
  | .accepts a b, .accepts c d => decide (a = c ∧ b = d)
  | _, _ => false

private theorem sameDemandRow_eq {n : Nat} (r q : Bound (Fin n)) :
    sameDemandRow r q = true → r = q := by
  cases r <;> cases q <;> try (intro impossible; contradiction)
  case accepts.accepts left right lo hi =>
    intro same
    have eq : left = lo ∧ right = hi := of_decide_eq_true same
    rw [eq.1,eq.2]

private def includesSymbolicName {n : Nat} (slots : List (SymbolicSlot n)) (i : Fin n) : Bool :=
  slots.any fun slot =>
    match slot with
    | .name j => decide (i = j)
    | .fixed _ => false

private theorem includesSymbolicName_mem {n : Nat} (slots : List (SymbolicSlot n)) (i : Fin n)
    (hit : includesSymbolicName slots i = true) : SymbolicSlot.name i ∈ slots := by
  obtain ⟨slot,mem,h⟩ := List.any_eq_true.mp hit
  cases slot with
  | fixed _ => contradiction
  | name j =>
    have eq : i = j := of_decide_eq_true h
    subst j
    exact mem

private def mirroredNameRow {n : Nat} (slots : List (SymbolicSlot n)) : Bound (Fin n) → Bool
  | .accepts (.param i) (.param j) => decide (i = j) && includesSymbolicName slots i
  | _ => false

private def SymbolicHead.inherited {s : Scheme} (h : SymbolicHead s) (row : Bound (Fin s.parameters)) : Bool :=
  s.bounds.any (sameDemandRow row) || mirroredNameRow h.slots row

/-- If a new arm tests an already-present row, or compares the two
views of a single name whose invariant point is well formed, that
row is true at every old witness. Such rows do not require finding a
new witness for the case, although we retain them in the packet. -/
private theorem SymbolicHead.inherited_holds {s : Scheme} (h : SymbolicHead s)
    (x : Assignment s.parameters) (coh : Coherent x)
    (prior : ∀ r ∈ s.bounds, Centers.Holds x r) (valid : (s.body.subst x).Valid)
    (r : Bound (Fin s.parameters)) (ok : h.inherited r = true) : Centers.Holds x r := by
  rcases Bool.or_eq_true_iff.mp ok with old | mirror
  · obtain ⟨q,mem,agree⟩ := List.any_eq_true.mp old
    exact (sameDemandRow_eq r q agree).symm ▸ prior q mem
  · cases r <;> try contradiction
    case accepts lo hi =>
      cases lo <;> try contradiction
      case param i =>
        cases hi <;> try contradiction
        case param j =>
          have evidence : (decide (i = j) && includesSymbolicName h.slots i) = true := mirror
          obtain ⟨eq,known⟩ := Bool.and_eq_true_iff.mp evidence
          have same : i = j := of_decide_eq_true eq
          subst j
          rw [h.src_view] at valid
          have mir := symbolic_slot_mirror x coh h.slots valid (.name i) (includesSymbolicName_mem h.slots i known)
          exact ⟨mir.1,mir.2.1,fun n q h => (mir.2.2 CastTable.empty n q).mpr h⟩


/-! A scoped arm generator shares its input telescope through every
    subexpression. In contrast, the public application combines fresh
    schemes from independent expressions. -/

private def scopedLiteral {n : Nat} : Literal → Ty (Fin n) .producer
  | .int _ => .int
  | .bool _ => .bool
  | .unit => .unit

private inductive ScopedCode {n : Nat} (locals : List (Ty (Fin n) .producer)) :
    Expr → Ty (Fin n) .producer → Type where
  | read {i : Nat} {type : Ty (Fin n) .producer} :
      locals[i]? = some type → ScopedCode locals (.var i) type
  | lit (value : Literal) : ScopedCode locals (.lit value) (scopedLiteral value)
  | call {f a : Expr} {arg out : Ty (Fin n) .producer} {inp : Ty (Fin n) .demand} :
      ScopedCode locals f (.arrow inp out) → ScopedCode locals a arg → ScopedCode locals (.app f a) out

  | field {e : Expr} {label : Nat} {fields : RecordTy (Fin n) .producer} {type : Ty (Fin n) .producer} :
      ScopedCode locals e (.record fields) → Ground.requiredField label fields = some type →
      ScopedCode locals (.field e label) type

private def ScopedCode.rows {n : Nat} {locals : List (Ty (Fin n) .producer)} :
    {e : Expr} → {type : Ty (Fin n) .producer} → ScopedCode locals e type → List (Bound (Fin n))
  | _,_, .read _ | _,_, .lit _ => []
  | _,_, @ScopedCode.call _ _ _ _ arg _ inp f a =>
    .accepts arg inp :: (f.rows ++ a.rows)
  | _,_, .field src _ => src.rows

private structure ScopedEmit {n : Nat} (locals : List (Ty (Fin n) .producer)) (e : Expr) where
  type : Ty (Fin n) .producer
  proof : ScopedCode locals e type

private def readScoped {n : Nat} (locals : List (Ty (Fin n) .producer)) : (e : Expr) →
    Option (ScopedEmit locals e)
  | .var i =>
    match ok : locals[i]? with
    | some type => some ⟨type,.read ok⟩
    | none => none
  | .lit l => some ⟨scopedLiteral l,.lit l⟩
  | .app fn arg => do
    let f ← readScoped locals fn
    let a ← readScoped locals arg
    match eq : f.type with
    | .arrow _input output => some ⟨output,.call (eq ▸ f.proof) a.proof⟩
    | _ => none
  | .field source label => do
    let rec ← readScoped locals source
    match eq : rec.type with
    | .record fields =>
      match found : Ground.requiredField label fields with
      | none => none
      | some type => some ⟨type,.field (eq ▸ rec.proof) found⟩
    | _ => none
  | _ => none
termination_by structural e => e

/-- Every derivation in the scoped emission grammar is actually read
by the recursive generator with the same result and constraint code.
This is generation completeness for that grammar, not unrestricted
source typing completeness. -/
private theorem readScoped_complete {n : Nat} {locals : List (Ty (Fin n) .producer)}
    {e : Expr} {ty : Ty (Fin n) .producer} (code : ScopedCode locals e ty) :
    readScoped locals e = some ⟨ty,code⟩ := by
  induction code with
  | read found =>
    rw [readScoped]
    split
    next actual same =>
      have eq := Option.some.inj (same.symm.trans found)
      cases eq
      rfl
    next none =>
      rw [none] at found
      contradiction
  | lit value => simp [readScoped]
  | call funCode argCode funRead argRead =>
    simp [readScoped,funRead,argRead]
  | field source found sourceRead =>
    simp [readScoped,sourceRead]
    split
    next none =>
      rw [none] at found
      contradiction
    next actual same =>
      have eq := Option.some.inj (same.symm.trans found)
      cases eq
      rfl

private def scopedBindings {n : Nat} (locals : List (Ty (Fin n) .producer)) (x : Assignment n)
    (captured : List Binding) : List Binding :=
  (locals.map (fun t => Binding.mono (t.subst x))) ++ captured

private theorem scoped_literal_view {n : Nat} (x : Assignment n) (l : Literal) :
    (scopedLiteral l).subst x = literalType l := by cases l <;> rfl


private structure SymbolicScope (env : Env) (s : Scheme) where
  head : SymbolicHead s
  decl : EnumDecl
  declaration : env.enums[head.family]? = some decl
  modes : decl.modes = head.modes

private def SymbolicScope.openLocals {env : Env} {s : Scheme} (sc : SymbolicScope env s)
    (fields : List (AnnotationTy (Fin sc.decl.modes.length))) : List (Ty (Fin s.parameters) .producer) :=
  fields.map (fun a => (a.toTy .producer).subst (sc.head.embed sc.decl sc.modes))

/-- The three binding patterns use the same case telescope. Only
their local monomorphic prefix differs. -/
private inductive SymbolicPattern {env : Env} {s : Scheme} (sc : SymbolicScope env s) :
    Pattern → List (Ty (Fin s.parameters) .producer) → Type where
  | declared {tag : Nat} {templates : List (AnnotationTy (Fin sc.decl.modes.length))} :
      sc.decl.constructors[tag]? = some templates →
      SymbolicPattern sc (.ctor sc.head.family tag templates.length) (sc.openLocals templates)
  | wild : SymbolicPattern sc .wildcard []
  | whole : SymbolicPattern sc .bind [s.body]

private structure SymbolicPrefix {env : Env} {s : Scheme} (sc : SymbolicScope env s) (p : Pattern) where
  locals : List (Ty (Fin s.parameters) .producer)
  view : SymbolicPattern sc p locals

private structure SymbolicArm {env : Env} {s : Scheme} (sc : SymbolicScope env s)
    (line : Pattern × Expr) where
  context : SymbolicPrefix sc line.1
  program : ScopedEmit context.locals line.2

private def symbolicDefault : Pattern → Bool
  | .wildcard | .bind => true
  | _ => false

private def symbolicCovered {env : Env} {s : Scheme} (sc : SymbolicScope env s)
    (arms : List (Pattern × Expr)) : Bool :=
  arms.any (fun line => symbolicDefault line.1) ||
    (List.range sc.decl.constructors.length).all (fun tag =>
      arms.any (fun line => matchesArmTag sc.head.family tag line.1))


private inductive SymbolicArms {env : Env} {s : Scheme} (sc : SymbolicScope env s) :
    List (Pattern × Expr) → Type where
  | nil : SymbolicArms sc []
  | cons {arm : Pattern × Expr} {rest : List (Pattern × Expr)} :
      SymbolicArm sc arm → SymbolicArms sc rest → SymbolicArms sc (arm :: rest)

private structure SymbolicProjection (env : Env) (s : Scheme) (arms : List (Pattern × Expr)) where
  scope : SymbolicScope env s
  branches : SymbolicArms scope arms
  nonempty : arms ≠ []
  coverage : symbolicCovered scope arms = true

private def readSymbolicScope (env : Env) (s : Scheme) : Option (SymbolicScope env s) :=
  match readSymbolicHead s with
  | none => none
  | some h =>
    match look : env.enums[h.family]? with
    | none => none
    | some decl =>
      if modes : decl.modes = h.modes then some ⟨h,decl,look,modes⟩ else none

private def readSymbolicPrefix {env : Env} {s : Scheme} (sc : SymbolicScope env s) :
    (p : Pattern) → Option (SymbolicPrefix sc p)
  | .wildcard => some ⟨[],.wild⟩
  | .bind => some ⟨[s.body],.whole⟩
  | .ctor fam tag arity =>
    if same : fam = sc.head.family then
      match found : sc.decl.constructors[tag]? with
      | none => none
      | some fields =>
        if len : fields.length = arity then
          let exactShape : Pattern.ctor sc.head.family tag fields.length = .ctor fam tag arity := by rw [same,len]
          some ⟨sc.openLocals fields, exactShape ▸ .declared found⟩
        else none
    else none

private def readSymbolicArm {env : Env} {s : Scheme} (sc : SymbolicScope env s)
    (arm : Pattern × Expr) : Option (SymbolicArm sc arm) := do
  let localView ← readSymbolicPrefix sc arm.1
  let pr ← readScoped localView.locals arm.2
  some ⟨localView,pr⟩


private def readSymbolicArms {env : Env} {s : Scheme} (sc : SymbolicScope env s) :
    (arms : List (Pattern × Expr)) → Option (SymbolicArms sc arms)
  | [] => some .nil
  | a :: more => do
    let branch ← readSymbolicArm sc a
    let other ← readSymbolicArms sc more
    some (.cons branch other)

private def readSymbolicProjection (env : Env) (s : Scheme) (arms : List (Pattern × Expr)) :
    Option (SymbolicProjection env s arms) :=
  if (readKnownCase s).isSome then none else do
    let scope ← readSymbolicScope env s
    if ne : arms ≠ [] then
      if allTags : symbolicCovered scope arms = true then
        let chosen ← readSymbolicArms scope arms
        some ⟨scope,chosen,ne,allTags⟩
      else none
    else none

private def SymbolicArm.body {env : Env} {s : Scheme} {sc : SymbolicScope env s}
    {line : Pattern × Expr} (branch : SymbolicArm sc line) : Ty (Fin s.parameters) .producer :=
  branch.program.type

/-- A single telescope is used by every arm. Joining their produced
types does not instantiate or identify two independent copies. -/
private def SymbolicArms.body {env : Env} {s : Scheme} {sc : SymbolicScope env s} :
    {arms : List (Pattern × Expr)} → SymbolicArms sc arms → Ty (Fin s.parameters) .producer
  | _, .nil => .never
  | _, .cons branch rest =>
    match rest with
    | .nil => branch.body
    | .cons _ _ => .union branch.body (body rest)
termination_by structural a => a

private theorem readSymbolicPrefix_complete {env : Env} {source : Scheme}
    {sc : SymbolicScope env source} {p : Pattern} {locals : List (Ty (Fin source.parameters) .producer)}
    (pattern : SymbolicPattern sc p locals) :
    readSymbolicPrefix sc p = some ⟨locals,pattern⟩ := by
  cases pattern with
  | wild => rfl
  | whole => rfl
  | declared lookup =>
    simp [readSymbolicPrefix]
    split
    next none =>
      rw [none] at lookup
      contradiction
    next fields same =>
      have eq := Option.some.inj (same.symm.trans lookup)
      cases eq
      simp

private theorem readSymbolicArm_complete {env : Env} {source : Scheme}
    {sc : SymbolicScope env source} {line : Pattern × Expr} (br : SymbolicArm sc line) :
    readSymbolicArm sc line = some br := by
  rcases br with ⟨⟨types,pattern⟩,⟨output,code⟩⟩
  simp [readSymbolicArm,readSymbolicPrefix_complete pattern,readScoped_complete code]

private theorem readSymbolicArms_complete {env : Env} {source : Scheme}
    {sc : SymbolicScope env source} {arms : List (Pattern × Expr)} (br : SymbolicArms sc arms) :
    readSymbolicArms sc arms = some br := by
  induction br with
  | nil => rfl
  | cons head rest ih => simp [readSymbolicArms,readSymbolicArm_complete head,ih]


private def SymbolicArms.rows {env : Env} {s : Scheme} {sc : SymbolicScope env s} :
    {arms : List (Pattern × Expr)} → SymbolicArms sc arms → List (Bound (Fin s.parameters))
  | _, .nil => []
  | _, .cons br more => br.program.proof.rows ++ rows more
termination_by structural a => a

private abbrev SymbolicProjection.packet {env : Env} {s : Scheme} {arms : List (Pattern × Expr)}
    (pr : SymbolicProjection env s arms) : Scheme :=
  ⟨s.parameters,pr.scope.head.keep :: (s.bounds ++ pr.branches.rows),pr.branches.body⟩

/-- Follow the existing finite signed graph. An upper fusion that
cannot be represented contributes bottom for that name only, not for
unrelated names with lower bounds. The exact verifier still checks
every row, and the resulting witness is never substituted into the
returned scheme. -/
private def symbolicFlowWitness (s : Scheme) : Assignment s.parameters :=
  let anchors := s.bounds.flatMap fun r => Ground.openAnchors r ++ Ground.reverseAnchors r
  let edges := Ground.structuralEdges s.bounds
  let next := Ground.cachedSuccessors edges
  Ground.cachedAssignment fun i =>
    (Ground.jointCentreAt (Ground.propagateAnchors next anchors i) i).getD .never

private theorem symbolicFlowWitness_coherent (s : Scheme) : Coherent (symbolicFlowWitness s) := by
  unfold symbolicFlowWitness
  exact Ground.cached_coherent _

private def checkSymbolicPacket (s : Scheme) : Bool :=
  Ground.checkOpen s || Ground.verifyWitness s (symbolicFlowWitness s)

private theorem checkSymbolicPacket_live (s : Scheme) (yes : checkSymbolicPacket s = true) :
    ∃ t, s.Instance t := by
  rcases Bool.or_eq_true_iff.mp yes with old | exactMixed
  · exact Ground.open_live s old
  · exact ⟨_,Ground.verified_instance s _ (symbolicFlowWitness_coherent _) exactMixed⟩

private theorem indexedSpine_modes {n : Nat} (p : Polarity) (x : Assignment n)
    (indices : List (Fin n)) : (indexedSpine p x indices).modes = List.replicate indices.length .invariant := by
  induction indices with
  | nil => rfl
  | cons i tail ih =>
    change .invariant :: (indexedSpine p x tail).modes = .invariant :: _
    rw [ih]

private theorem resolvedSlotSpine_modes {n : Nat} (p : Polarity) (x : Assignment n)
    (slots : List (SymbolicSlot n)) :
    (resolvedSlotSpine p x slots).modes = List.replicate slots.length .invariant := by
  induction slots with
  | nil => rfl
  | cons slot tail ih =>
    change .invariant :: (resolvedSlotSpine p x tail).modes = .invariant :: _
    rw [ih]

private theorem resolvedSlotSpine_exposes_self {n : Nat} (x : Assignment n) (slots : List (SymbolicSlot n)) :
    (resolvedSlotSpine .producer x slots).Exposes (resolvedSlotSpine .producer x slots) := by
  induction slots with
  | nil => simp [resolvedSlotSpine,TyArgs.Exposes]
  | cons i rest ih => simp [resolvedSlotSpine,TyArgs.Exposes,ih]

private def SourceWitness (s : Scheme) (x : Assignment s.parameters) : Prop :=
  Coherent x ∧ (∀ b ∈ s.bounds, Centers.Holds x b) ∧ (s.body.subst x).Valid

private theorem source_instance_of_witness (s : Scheme) (x : Assignment s.parameters) (w : SourceWitness s x) :
    s.Instance (s.body.subst x) := by
  refine ⟨w.2.2,x,w.1,?_,rfl⟩
  intro b mem
  cases b <;> exact w.2.1 _ mem

private abbrev SymbolicProjection.payload {env : Env} {s : Scheme} {arms : List (Pattern × Expr)}
    (pr : SymbolicProjection env s arms) (x : Assignment s.parameters) : MonoTy :=
  pr.branches.body.subst x

private theorem SymbolicScope.payload_valid {env : Env} {s : Scheme} (sc : SymbolicScope env s)
    (x : Assignment s.parameters) (w : SourceWitness s x) (a : AnnotationTy (Fin sc.decl.modes.length)) :
    ((a.toTy .producer).subst (sc.head.assign sc.decl sc.modes x)).Valid := by
  have valid := w.2.2
  rw [sc.head.src_view] at valid
  exact (annotation_mirrored _ (sc.head.scoped_mirror _ _ x w.1 valid) a).1

private theorem lookup_field_subst {n : Nat} {p : Polarity} (x : Assignment n)
    (label : Nat) (fs : RecordTy (Fin n) p) (ty : Ty (Fin n) p)
    (found : Ground.requiredField label fs = some ty) :
    Ground.requiredField label (fs.subst x) = some (ty.subst x) := by
  induction fs using RecordTy.rec
    (motive_1 := fun _ _ => True) (motive_2 := fun _ _ => True)
  all_goals try (exact True.intro)
  all_goals try contradiction
  case cons key here tail _ ih =>
    by_cases same : key = label
    · have eq : here = ty := by simpa [Ground.requiredField,same] using found
      simp [Ground.requiredField,RecordTy.subst,eq,same]
    · have carry : Ground.requiredField label tail = some ty := by
        simpa [Ground.requiredField,same,Ne.symm same] using found
      simpa [Ground.requiredField,RecordTy.subst,same,Ne.symm same] using ih ty carry

private theorem lookup_field_valid {p : Polarity} (label : Nat) (fs : RecordTy Empty p)
    (ty : Ty Empty p) (valid : fs.Valid) (found : Ground.requiredField label fs = some ty) :
    ty.Valid := by
  induction fs using RecordTy.rec
    (motive_1 := fun _ _ => True) (motive_2 := fun _ _ => True)
  all_goals try (exact True.intro)
  all_goals try contradiction
  case cons key here tail _ ih =>
    by_cases same : key = label
    · have eq : here = ty := by simpa [Ground.requiredField,same] using found
      exact eq ▸ valid.1
    · exact ih ty valid.2 (by simpa [Ground.requiredField,same,Ne.symm same] using found)

private theorem lookup_field_observes {p : Polarity} (label : Nat) (fs : RecordTy Empty p)
    (ty : Ty Empty p) (found : Ground.requiredField label fs = some ty) (c : CastTable)
    (depth : Nat) (test : Probe) :
    Probe.holdsAt c depth (.record fs) (.field label test) ↔ Probe.holdsAt c depth ty test := by
  induction fs using RecordTy.rec
    (motive_1 := fun _ _ => True) (motive_2 := fun _ _ => True)
  all_goals try (exact True.intro)
  all_goals try contradiction
  case cons key here tail _ ih =>
    rw [fieldAtCons]
    by_cases same : key = label
    · have eq : here = ty := by simpa [Ground.requiredField,same] using found
      simp [eq,same]
    · rw [ite_eq_right same]
      exact ih ty (by simpa [Ground.requiredField,same,Ne.symm same] using found)

private theorem one_field_read {p : Polarity} (c : CastTable) (depth label : Nat) (ty : Ty Empty p)
    (test : Probe) : Probe.holdsAt c depth (.record (.cons label ty .nil)) (.field label test) ↔
      Probe.holdsAt c depth ty test := by
  rw [fieldAtCons,ite_eq_left rfl]

private theorem restrict_to_field (fs : RecordTy Empty .producer) (label : Nat) (ty : MonoTy)
    (found : Ground.requiredField label fs = some ty) (valid : fs.Valid) :
    Subtype (.record fs) (.record (.cons label ty .nil)) := by
  refine ⟨valid,⟨lookup_field_valid label fs ty valid found,trivial⟩,?_⟩
  intro c d fit
  refine ⟨valid,fit.2.1,?_⟩
  intro k q ask
  have read := fit.2.2 k q ask
  cases q <;> try (cases k <;> exact read)
  case field key test =>
    by_cases same : label = key
    · subst key
      exact (lookup_field_observes label fs ty found c k test).mpr
        ((one_field_read c k label ty test).mp read)
    · rw [fieldAtCons,ite_eq_right same] at read
      cases k <;> contradiction

private theorem accepts_single_field (c : CastTable) (label : Nat) (a : MonoTy) (b : Demand)
    (hit : Accepts c a b) : Accepts c (.record (.cons label a .nil)) (.record (.cons label b .nil)) := by
  refine ⟨⟨hit.1,trivial⟩,⟨hit.2.1,trivial⟩,?_⟩
  intro k q ask
  cases q <;> try (cases k <;> exact ask)
  case field i probe =>
    by_cases same : label = i
    · subst i
      exact (one_field_read c k label a probe).mpr
        (hit.2.2 k probe ((one_field_read CastTable.empty k label b probe).mp ask))
    · rw [fieldAtCons,ite_eq_right same] at ask
      cases k <;> contradiction

private theorem accepts_field_result (c : CastTable) (fs : RecordTy Empty .producer) (label : Nat)
    (a : MonoTy) (b : Demand) (found : Ground.requiredField label fs = some a)
    (hit : Accepts c (.record fs) (.record (.cons label b .nil))) : Accepts c a b := by
  refine ⟨lookup_field_valid label fs a hit.1 found,hit.2.1.1,?_⟩
  intro k q ask
  exact (lookup_field_observes label fs a found c k q).mp
    (hit.2.2 k (.field label q) ((one_field_read CastTable.empty k label b q).mpr ask))

private theorem subtype_field_result (fs : RecordTy Empty .producer) (label : Nat)
    (a b : MonoTy) (found : Ground.requiredField label fs = some a)
    (hit : Subtype (.record fs) (.record (.cons label b .nil))) : Subtype a b := by
  refine ⟨lookup_field_valid label fs a hit.1 found,hit.2.1.1,?_⟩
  intro c d ask
  exact accepts_field_result c fs label a d found (hit.2.2 _ _ (accepts_single_field c label b d ask))


private theorem scoped_lookup {n : Nat} {locals : List (Ty (Fin n) .producer)} {i : Nat}
    {type : Ty (Fin n) .producer} (read : locals[i]? = some type) (x : Assignment n)
    (captured : List Binding) :
    (scopedBindings locals x captured)[i]? = some (.mono (type.subst x)) := by
  unfold scopedBindings
  have bound := (List.getElem?_eq_some_iff.mp read).choose
  have within : i < (locals.map (fun t => Binding.mono (t.subst x))).length := by simpa using bound
  rw [List.getElem?_append_left within,List.getElem?_map,read]
  rfl

private theorem ScopedCode.sound {n : Nat} {locals : List (Ty (Fin n) .producer)}
    {e : Expr} {type : Ty (Fin n) .producer} (code : ScopedCode locals e type)
    (enums : List EnumDecl) (x : Assignment n) (captured : List Binding)
    (localValid : ∀ t ∈ locals, (t.subst x).Valid) (holds : ∀ r ∈ code.rows, Centers.Holds x r) :
    (type.subst x).Valid ∧ LocalTyping enums (scopedBindings locals x captured) e (type.subst x) := by
  induction code with
  | read hit =>
    exact ⟨localValid _ (List.mem_of_getElem? hit),.var (scoped_lookup hit x captured) .mono⟩
  | lit value =>
    rw [scoped_literal_view]
    refine ⟨literal_valid value,?_⟩
    cases value <;> exact .lit
  | call fn ar ihF ihA =>
    have ⟨validF,typedF⟩ := ihF (fun r member => holds _ (.tail _ (List.mem_append_left _ member)))
    have ⟨_,typedA⟩ := ihA (fun r member => holds _ (.tail _ (List.mem_append_right _ member)))
    have fit := holds _ (.head _)
    exact ⟨validF.2,.app typedF (.check typedA fit)⟩
  | field source found ih =>
    have ⟨validRec,typedRec⟩ := ih holds
    have read := lookup_field_subst x _ _ _ found
    have cast := restrict_to_field _ _ _ read validRec
    exact ⟨cast.2.1.1,.field (.subsume typedRec cast)⟩



private theorem SymbolicScope.locals_subst {env : Env} {s : Scheme} (sc : SymbolicScope env s)
    (x : Assignment s.parameters) (fields : List (AnnotationTy (Fin sc.decl.modes.length))) :
    (sc.openLocals fields).map (fun t => t.subst x) =
      fields.map (fun a => (a.toTy .producer).subst (sc.head.assign sc.decl sc.modes x)) := by
  induction fields with
  | nil => rfl
  | cons a rest ih =>
    change ((a.toTy .producer).subst (sc.head.embed sc.decl sc.modes)).subst x ::
      (sc.openLocals rest).map (fun t => t.subst x) = _
    rw [Application.subst_comp,ih]
    rfl

private theorem SymbolicScope.locals_valid {env : Env} {s : Scheme} (sc : SymbolicScope env s)
    (x : Assignment s.parameters) (w : SourceWitness s x) (fields : List (AnnotationTy (Fin sc.decl.modes.length))) :
    ∀ t ∈ sc.openLocals fields, (t.subst x).Valid := by
  intro t mem
  obtain ⟨a,_,rfl⟩ := List.mem_map.mp mem
  rw [Application.subst_comp]
  exact sc.payload_valid x w a

private theorem SymbolicScope.bindings_eq {env : Env} {s : Scheme} (sc : SymbolicScope env s)
    (x : Assignment s.parameters) (fields : List (AnnotationTy (Fin sc.decl.modes.length)))
    (captured : List Binding) :
    scopedBindings (sc.openLocals fields) x captured =
      (fields.map (fun a => (a.toTy .producer).subst (sc.head.assign sc.decl sc.modes x))).map Binding.mono ++ captured := by
  have first : ((sc.openLocals fields).map (fun t => t.subst x)).map Binding.mono ++ captured =
      scopedBindings (sc.openLocals fields) x captured := by
    rw [List.map_map]
    rfl
  rw [← first,sc.locals_subst]

private theorem SymbolicPattern.locals_valid {env : Env} {s : Scheme} {sc : SymbolicScope env s}
    {p : Pattern} {types : List (Ty (Fin s.parameters) .producer)}
    (pat : SymbolicPattern sc p types) (x : Assignment s.parameters) (w : SourceWitness s x) :
    ∀ t ∈ types, (t.subst x).Valid := by
  cases pat with
  | wild => simp
  | whole =>
    intro t mem
    have eq := List.mem_singleton.mp mem
    exact eq.symm ▸ w.2.2
  | declared found => exact sc.locals_valid x w _

private theorem SymbolicArm.sound {env : Env} {s : Scheme} {sc : SymbolicScope env s} {line : Pattern × Expr}
    (br : SymbolicArm sc line) (x : Assignment s.parameters) (w : SourceWitness s x)
    (rows : ∀ r ∈ br.program.proof.rows, Centers.Holds x r) :
    (br.body.subst x).Valid ∧ ArmsTyping env.enums (env.locals.map Binding.signature) (s.body.subst x)
      [line] (br.body.subst x) := by
  obtain ⟨p,e⟩ := line
  obtain ⟨⟨locals,pattern⟩,program⟩ := br
  obtain ⟨valid,typed⟩ := program.proof.sound env.enums x (env.locals.map Binding.signature)
    (pattern.locals_valid x w) rows
  refine ⟨valid,.cons (locals := locals.map (fun t => t.subst x)) ?_ ?_ .nil⟩
  · cases pattern with
    | wild => rfl
    | whole => rfl
    | declared lookup =>
      rename_i tag fields
      let assignment := sc.head.assign sc.decl sc.modes x
      refine ⟨sc.decl,sc.declaration,fields,lookup,rfl,assignment,
        sc.head.scoped_coherent _ _ x w.1,?_,sc.locals_subst x fields,?_⟩
      · rw [symbolic_result sc.head sc.decl sc.modes x .producer,sc.head.src_view]
        exact ⟨sc.head.src_view x ▸ w.2.2,rfl,resolvedSlotSpine_exposes_self x sc.head.slots⟩
      · intro ty member
        obtain ⟨a,mem,eq⟩ := List.mem_map.mp member
        exact eq ▸ (SymbolicPattern.declared lookup).locals_valid x w a mem
  · change LocalTyping env.enums ((locals.map (fun t => t.subst x)).map Binding.mono ++
      env.locals.map Binding.signature) e (program.type.subst x)
    simpa only [List.map_map,Function.comp_def,scopedBindings] using typed


private theorem SymbolicArms.sound {env : Env} {s : Scheme} {sc : SymbolicScope env s}
    {arms : List (Pattern × Expr)} (br : SymbolicArms sc arms) (x : Assignment s.parameters)
    (w : SourceWitness s x) (rows : ∀ r ∈ br.rows, Centers.Holds x r) :
    (br.body.subst x).Valid ∧ ArmsTyping env.enums (env.locals.map Binding.signature)
      (s.body.subst x) arms (br.body.subst x) := by
  induction br with
  | nil => exact ⟨trivial,.nil⟩
  | cons hd more ih =>
    have ⟨live,single⟩ := hd.sound x w (fun r mem => rows r (List.mem_append_left _ mem))
    have remain := ih (fun r mem => rows r (List.mem_append_right _ mem))
    cases more with
    | nil => exact ⟨live,single⟩
    | cons next tail =>
      exact ⟨⟨live,remain.1⟩,DeferredCase.collect_arms live remain.1 single remain.2⟩

private theorem SymbolicProjection.emits_instance {env : Env} {s : Scheme} {arms : List (Pattern × Expr)}
    (pr : SymbolicProjection env s arms) (x : Assignment s.parameters) (w : SourceWitness s x)
    (extra : ∀ r ∈ pr.branches.rows, Centers.Holds x r) :
    pr.packet.Instance (pr.payload x) := by
  refine ⟨(pr.branches.sound x w extra).1,x,w.1,?_,rfl⟩
  intro b mem
  change b ∈ pr.scope.head.keep :: (s.bounds ++ pr.branches.rows) at mem
  rcases List.mem_cons.mp mem with rfl | prior
  · exact (pr.scope.head.keep_iff x w.1).mpr w.2.2
  · rcases List.mem_append.mp prior with old | new
    · cases b <;> exact w.2.1 _ old
    · cases b <;> exact extra _ new

private theorem SymbolicProjection.reads_instance {env : Env} {s : Scheme} {arms : List (Pattern × Expr)}
    (pr : SymbolicProjection env s arms) {t : MonoTy} (inst : pr.packet.Instance t) :
    ∃ x, SourceWitness s x ∧ (∀ r ∈ pr.branches.rows, Centers.Holds x r) ∧ pr.payload x = t := by
  obtain ⟨_,x,coh,rules,ret⟩ := inst
  refine ⟨x,⟨coh,?_,?_⟩,?_,ret⟩
  · intro b mem
    cases b <;> exact rules _ (.tail _ (List.mem_append_left _ mem))
  · exact (pr.scope.head.keep_iff x coh).mp (rules _ (.head _))
  · intro b mem
    cases b <;> exact rules _ (.tail _ (List.mem_append_right _ mem))


/-- Run the exact shared-name phase on any scheme, without assuming
it was generated by one particular expression. -/
def primitiveSchemeDecision (s : Scheme) : Option Bool := PrimitiveCase.solveScheme s

theorem primitiveSchemeDecision_exact (s : Scheme) (answer : Bool)
    (read : primitiveSchemeDecision s = some answer) :
    answer = true ↔ ∃ t, s.Instance t :=
  PrimitiveCase.solveScheme_exact s answer read

private def checkCallPacket (s : Scheme) : Bool :=
  match primitiveSchemeDecision s with
  | some answer => answer
  | none => Ground.checkOpen s

private theorem checkCallPacket_live (s : Scheme) (yes : checkCallPacket s = true) :
    ∃ t, s.Instance t := by
  cases h : primitiveSchemeDecision s with
  | none => exact Ground.open_live s (by simpa [checkCallPacket,h] using yes)
  | some answer =>
    exact (primitiveSchemeDecision_exact s answer h).mp (by simpa [checkCallPacket,h] using yes)

private theorem checkCallPacket_of_old (s : Scheme) (yes : Ground.checkOpen s = true) :
    checkCallPacket s = true := by
  cases h : primitiveSchemeDecision s with
  | none => simp [checkCallPacket,h,yes]
  | some answer =>
    simpa [checkCallPacket,h] using
      (primitiveSchemeDecision_exact s answer h).mpr (Ground.open_live s yes)

private theorem checkCallPacket_ground (s : Scheme) (closed : s.parameters = 0)
    (supported : ∀ b ∈ s.bounds, Ground.supported b) :
    checkCallPacket s = true ↔ ∃ t, s.Instance t :=
  ⟨checkCallPacket_live s,fun witness => checkCallPacket_of_old s
    ((Ground.open_closed s closed supported).mpr witness)⟩

/-- The exact phase is a reader and solver for the whole case packet,
including the preserved source row and the result's own validity. -/
private def primitiveProjectionCheck {env : Env} {s : Scheme} {arms : List (Pattern × Expr)}
    (pr : SymbolicProjection env s arms) : Option Bool :=
  PrimitiveCase.solveScheme pr.packet

private theorem primitiveProjectionCheck_exact {env : Env} {s : Scheme} {arms : List (Pattern × Expr)}
    (pr : SymbolicProjection env s arms) {answer : Bool}
    (got : primitiveProjectionCheck pr = some answer) :
    answer = true ↔ ∃ t, pr.packet.Instance t :=
  PrimitiveCase.solveScheme_exact _ answer got

private def finalizeSymbolic {env : Env} {s : Scheme} {arms : List (Pattern × Expr)}
    (pr : SymbolicProjection env s arms) : Option (Except InferError Scheme) :=
  match primitiveProjectionCheck pr with
  | some true => some (.ok pr.packet)
  | some false => some (.error .untypable)
  | none =>
    if pr.branches.rows.all pr.scope.head.inherited || checkSymbolicPacket pr.packet then
      some (.ok pr.packet) else none

private theorem finalizeSymbolic_from_old {env : Env} {s : Scheme} {arms : List (Pattern × Expr)}
    (pr : SymbolicProjection env s arms) (yes : Ground.checkOpen pr.packet = true) :
    finalizeSymbolic pr = some (.ok pr.packet) := by
  cases h : primitiveProjectionCheck pr with
  | none => simp [finalizeSymbolic,h,checkSymbolicPacket,yes]
  | some b =>
    have same := (primitiveProjectionCheck_exact pr h).mpr (Ground.open_live _ yes)
    simp [finalizeSymbolic,h,same]

private def symbolicCase (env : Env) (s : Scheme) (arms : List (Pattern × Expr)) :
    Option (Except InferError Scheme) := do
  let pr ← readSymbolicProjection env s arms
  finalizeSymbolic pr

private theorem symbolicCase_readback {env : Env} {s : Scheme} {arms : List (Pattern × Expr)} {r : Scheme}
    (ok : symbolicCase env s arms = some (.ok r)) :
    ∃ pr : SymbolicProjection env s arms, pr.packet = r ∧
      (pr.branches.rows.all pr.scope.head.inherited = true ∨ ∃ t, pr.packet.Instance t) := by
  obtain ⟨pr,_,selected⟩ := Option.bind_eq_some_iff.mp ok
  change finalizeSymbolic pr = some (.ok r) at selected
  cases h : primitiveProjectionCheck pr with
  | none =>
    simp only [finalizeSymbolic,h] at selected
    split at selected
    · rename_i yes
      rcases Bool.or_eq_true_iff.mp yes with inherited | checked
      · exact ⟨pr,Except.ok.inj (Option.some.inj selected),.inl inherited⟩
      · exact ⟨pr,Except.ok.inj (Option.some.inj selected),.inr (checkSymbolicPacket_live _ checked)⟩
    · contradiction
  | some a =>
    cases a
    · simp [finalizeSymbolic,h] at selected
    · have same : pr.packet = r := by simpa [finalizeSymbolic,h] using selected
      exact ⟨pr,same,.inr ((primitiveProjectionCheck_exact pr h).mp rfl)⟩

#print axioms primitiveProjectionCheck_exact

private theorem SymbolicProjection.sound {env : Env} {s : Scheme} {arms : List (Pattern × Expr)}
    (pr : SymbolicProjection env s arms) (source : Expr) (x : Assignment s.parameters)
    (w : SourceWitness s x) (extra : ∀ r ∈ pr.branches.rows, Centers.Holds x r)
    (typedSource : Typing env source (s.body.subst x)) :
    Typing env (.caseE source arms) (pr.payload x) := by
  refine LocalTyping.caseE typedSource pr.nonempty ?_ (pr.branches.sound x w extra).2
  let sc := pr.scope
  rcases Bool.or_eq_true_iff.mp pr.coverage with defaults | byTag
  · obtain ⟨⟨p,e⟩,mem,seen⟩ := List.any_eq_true.mp defaults
    refine .inl ⟨(p,e),mem,?_⟩
    cases p <;> first | rfl | contradiction
  ·
    refine .inr ⟨sc.head.family,sc.decl,resolvedSlotSpine .producer x sc.head.slots,
      sc.head.src_view x,sc.declaration,(resolvedSlotSpine_modes _ _ _).trans sc.modes.symm,?_⟩
    intro tag tagInRange
    obtain ⟨⟨pat,e⟩,mem,seen⟩ :=
      List.any_eq_true.mp (List.all_eq_true.mp byTag tag (List.mem_range.mpr tagInRange))
    refine ⟨(pat,e),mem,?_⟩
    cases pat
    case ctor f i ar =>
      have check : ((f == sc.head.family) && (i == tag)) = true := seen
      obtain ⟨fam,chosen⟩ := Bool.and_eq_true_iff.mp check
      have sameF := beq_iff_eq.mp fam
      have sameTag := beq_iff_eq.mp chosen
      subst f
      subst i
      change ((sc.head.family == sc.head.family) && (tag == tag)) = true
      simp
    all_goals contradiction


namespace IdentityLambda

private theorem result_at_arrow {c : CastTable} {d : Demand} {a b : MonoTy}
    {r : MonoTy} {s : Demand} (sub : Subtype a b)
    (old : Accepts c (Ty.arrow d b) (Ty.arrow r s)) :
    Accepts c (Ty.arrow d a) (Ty.arrow r s) := by
  have output : Accepts c b s := by
    refine ⟨sub.2.1,old.2.1.2,?_⟩
    intro n q hq
    have call := old.2.2 n (.call r q)
    cases n with
    | zero => exact (call ⟨trivial,hq⟩).2
    | succ _ => exact (call ⟨fun _ h => h,hq⟩).2
  have improved := sub.2.2 c s output
  refine ⟨⟨old.1.1,sub.1⟩,old.2.1,?_⟩
  intro n q ask
  have before := old.2.2 n q ask
  cases q <;> try (cases n <;> exact before)
  case call v probe =>
    cases n with
    | zero => exact ⟨before.1,improved.2.2 0 probe ask.2⟩
    | succ n => exact ⟨before.1,improved.2.2 (n+1) probe ask.2⟩

private theorem inter_probe {c : CastTable} {n : Nat} {q : Probe} {a b : Demand} :
    Probe.holdsAt c n (.inter a b) q ↔ Probe.holdsAt c n a q ∨ Probe.holdsAt c n b q := by
  cases n <;> cases q <;> first | rfl | simp [Probe.holdsAt,Probe.step]

private def CovariantArrowResult (c : CastTable) (d : Demand) (a b : MonoTy)
    {p : Polarity} (req : Ty Empty p) : Prop :=
  match p with
  | .producer => True
  | .demand => Accepts c (Ty.arrow d b) req → Accepts c (Ty.arrow d a) req

private theorem arrow_result {c : CastTable} (d : Demand) {a b : MonoTy}
    (sub : Subtype a b) {p : Polarity} (req : Ty Empty p) :
    CovariantArrowResult c d a b req := by
  induction req using Ty.rec (motive_2 := fun _ _ => True) (motive_3 := fun _ _ => True)
  all_goals try exact True.intro
  case inter l r il ir =>
    intro old
    have hl := il ⟨old.1,old.2.1.1,fun n q fit => old.2.2 n q (inter_probe.mpr (.inl fit))⟩
    have hr := ir ⟨old.1,old.2.1.2,fun n q fit => old.2.2 n q (inter_probe.mpr (.inr fit))⟩
    refine ⟨hl.1,old.2.1,fun n q fit => ?_⟩
    rcases inter_probe.mp fit with left | right
    · exact hl.2.2 n q left
    · exact hr.2.2 n q right
  case arrow =>
    rename_i mode dom out idom iout
    cases mode
    · trivial
    · exact result_at_arrow sub
  case any =>
    rename_i mode
    cases mode
    · trivial
    · intro old
      refine ⟨⟨old.1.1,sub.1⟩,trivial,?_⟩
      intro n q h
      cases n <;> cases q <;> first | contradiction | exact True.intro
  case int =>
    rename_i mode
    cases mode
    · trivial
    · intro old
      exact (old.2.2 0 .int (.inl rfl)).elim
  case bool =>
    rename_i mode
    cases mode
    · trivial
    · intro old
      exact (old.2.2 0 .bool (.inl rfl)).elim
  case unit =>
    rename_i mode
    cases mode
    · trivial
    · intro old
      exact (old.2.2 0 .unit (.inl rfl)).elim
  case never =>
    rename_i mode
    cases mode
    · trivial
    · intro old
      exact (old.2.2 0 .int trivial).elim
  case record =>
    rename_i mode fs ih
    cases mode
    · trivial
    · intro old
      exact (old.2.2 0 .records trivial).elim
  case tycon =>
    rename_i mode f as ih
    cases mode
    · trivial
    · cases as
      case nil =>
        intro old
        exact (old.2.2 0 (.nominal f) (.inl rfl)).elim
      case cov _ tail =>
        intro old
        exact (old.2.2 0 (.applied f (.covariant :: tail.modes)) ⟨rfl,rfl⟩).elim
      case contra _ tail =>
        intro old
        exact (old.2.2 0 (.applied f (.contravariant :: tail.modes)) ⟨rfl,rfl⟩).elim
      case inv _ _ tail =>
        intro old
        exact (old.2.2 0 (.applied f (.invariant :: tail.modes)) ⟨rfl,rfl⟩).elim
      case unused tail =>
        intro old
        exact (old.2.2 0 (.applied f (.unused :: tail.modes)) ⟨rfl,rfl⟩).elim
  all_goals rename_i _ impossible; exact Empty.elim impossible

theorem arrow_result_subtype (d : Demand) (valid : d.Valid) {a b : MonoTy} (sub : Subtype a b) :
    Subtype (Ty.arrow d a) (Ty.arrow d b) :=
  ⟨⟨valid,sub.1⟩,⟨valid,sub.2.1⟩,fun _table req => arrow_result d sub req⟩

#print axioms arrow_result_subtype

private theorem reflSub (a : MonoTy) (good : a.Valid) : Subtype a a :=
  ⟨good,good,fun _ _ x => x⟩

private theorem transSub {a b c : MonoTy} (ab : Subtype a b) (bc : Subtype b c) :
    Subtype a c :=
  ⟨ab.1,bc.2.1,fun table t h => ab.2.2 table t (bc.2.2 table t h)⟩

private def ParameterBody (ctx : List Binding) (e : Expr)
    {p : Polarity} (target : Ty Empty p) : Prop :=
  match p with
  | .demand => True
  | .producer => ∀ input rest, ctx = .parameter input :: rest → e = .var 0 →
      ∃ t : MonoTy, t.Valid ∧ (∀ table, Guarantees table input t) ∧ Subtype t target

private theorem away_from_parameter {ctx : List Binding} {e : Expr} {p : Polarity}
    {t : Ty Empty p} (notVar : e ≠ .var 0) : ParameterBody ctx e t := by
  cases p
  · intro _ _ _ h
    exact (notVar h).elim
  · trivial

private theorem parameter_body_base {enums : List EnumDecl} {ctx : List Binding} {e : Expr}
    {p : Polarity} {t : Ty Empty p} (typed : LocalTyping enums ctx e t) :
    ParameterBody ctx e t := by
  induction typed using LocalTyping.rec
    (motive_2 := fun _ {_} _ _ => True) (motive_3 := fun _ _ _ _ => True)
    (motive_4 := fun _ _ _ _ _ => True)
  all_goals try exact True.intro
  case var mode ctx idx b t hit use _ =>
    cases mode
    · intro input rest context term
      cases term
      subst ctx
      have same : b = .parameter input := Option.some.inj hit.symm
      subst b
      cases use with
      | parameter valid guarantees => exact ⟨t,valid,guarantees,reflSub t valid⟩
    · trivial
  case subsume _ _ _ _ _ sub ih =>
    intro input rest ctx term
    obtain ⟨type,valid,observe,below⟩ := ih input rest ctx term
    exact ⟨type,valid,observe,transSub below sub⟩
  all_goals try (intros; exact True.intro)
  all_goals apply away_from_parameter; intro bad; contradiction

private def LamBase (enums : List EnumDecl) (ctx : List Binding) (expr : Expr)
    {p : Polarity} (t : Ty Empty p) : Prop :=
  match p with
  | .demand => True
  | .producer => expr = .lam (.var 0) →
      ∃ inp : Demand, ∃ out : MonoTy, inp.Valid ∧
        LocalTyping enums (.parameter inp :: ctx) (.var 0) out ∧
          ((Ty.arrow inp out) = t ∨ Subtype (Ty.arrow inp out) t)

private theorem away_from_identity {enums : List EnumDecl} {ctx : List Binding}
    {e : Expr} {p : Polarity} {t : Ty Empty p} (no : e ≠ .lam (.var 0)) : LamBase enums ctx e t := by
  cases p
  · exact fun h => (no h).elim
  · trivial

private theorem identity_lambda_base {enums : List EnumDecl} {ctx : List Binding} {e : Expr}
    {p : Polarity} {t : Ty Empty p} (typed : LocalTyping enums ctx e t) :
    LamBase enums ctx e t := by
  induction typed using LocalTyping.rec
    (motive_2 := fun _ {_} _ _ => True) (motive_3 := fun _ _ _ _ => True)
    (motive_4 := fun _ _ _ _ _ => True)
  all_goals try exact True.intro
  case lam ctx inp out body good typed _ =>
    intro same
    cases same
    exact ⟨inp,out,good,typed,.inl rfl⟩
  case subsume _ _ _ _ _ below ih =>
    intro same
    obtain ⟨inp,out,good,body,prior⟩ := ih same
    exact ⟨inp,out,good,body,.inr (prior.elim (fun eq => eq.symm ▸ below) (fun old => transSub old below))⟩
  all_goals try (intros; exact True.intro)
  all_goals apply away_from_identity; intro h; contradiction

private def idPacket : Scheme := ⟨1,[],Ty.arrow (.param 0) (.param 0)⟩

theorem identity_packet_covers_every_target (env : Env) (target : MonoTy)
    (typed : Typing env (.lam (.var 0)) target) :
    ∃ u, idPacket.Instance u ∧ Subtype u target := by
  obtain ⟨inp,out,inOK,body,below⟩ := identity_lambda_base typed rfl
  obtain ⟨t,valid,obs,sub⟩ := parameter_body_base body inp _ rfl rfl
  let x : Assignment 1 := fun p _ => match p with
    | .producer => t
    | .demand => inp
  have witness : idPacket.Instance (.arrow inp t) := by
    refine ⟨⟨inOK,valid⟩,x,fun _ => ⟨inOK,valid,obs⟩,?_ ,rfl⟩
    intro _ h
    cases h
  have rebuilt := arrow_result_subtype inp inOK sub
  exact ⟨_,witness,below.elim (fun eq => eq ▸ rebuilt) (fun weak => transSub rebuilt weak)⟩

theorem identity_packet_sound (env : Env) (t : MonoTy) (witness : idPacket.Instance t) :
    Typing env (.lam (.var 0)) t := by
  obtain ⟨_,x,coh,_,rfl⟩ := witness
  let i : Fin idPacket.parameters := ⟨0,by change 0 < 1; decide⟩
  exact .lam (coh i).1 (.var rfl (.parameter (coh i).2.1 (coh i).2.2))

theorem identity_packet_live : ∃ t, idPacket.Instance t := by
  let x : Assignment 1 := fun _ _ => .int
  have mirror : Mirrored (x .producer 0) (x .demand 0) :=
    Ground.closed_annotation_mirrored .int
  exact ⟨Ty.arrow .int .int,⟨mirror.2.1,mirror.1⟩,x,
    (fun _ => ⟨mirror.2.1,mirror.1,fun c d q h => (mirror.2.2 c d q).mp h⟩),
    (fun _ h => by cases h),rfl⟩

theorem identity_packet_exact (env : Env) (target : MonoTy) :
    Typing env (.lam (.var 0)) target ↔ ∃ u, idPacket.Instance u ∧ Subtype u target :=
  ⟨identity_packet_covers_every_target env target,
    fun ⟨u,inst,sub⟩ => .subsume (identity_packet_sound env u inst) sub⟩

#print axioms identity_packet_covers_every_target
#print axioms identity_packet_sound
#print axioms identity_packet_live
#print axioms identity_packet_exact


end IdentityLambda
namespace LambdaReads

/-- Observe the demand made of a particular argument field. An
intersection combines the observations of both sides that name
the field; it need not have one mirrored producer view. -/
private def mergeFieldDemand (a b : Option Demand) : Option Demand :=
  match a,b with
  | none,other => other
  | other,none => other
  | some l,some r => some (.inter l r)

private def meetFieldSupply (l r : Option MonoTy) : Option MonoTy :=
  match l,r with
  | some a,some b => some (.union a b)
  | _,_ => none

private def projected (key : Nat) : {p : Polarity} → Ty Empty p → Option (Ty Empty p)
  | _,.never => some .never
  | _,.record fs => Ground.fieldAt fs key
  | .demand,.inter l r => mergeFieldDemand (projected key l) (projected key r)
  | .producer,.union l r => meetFieldSupply (projected key l) (projected key r)
  | _,_ => none
termination_by structural _ r => r

private abbrev projectedDemand (key : Nat) (r : Demand) : Option Demand := projected key r

private def fieldObserves (c : CastTable) (depth : Nat) (q : Probe) {p : Polarity} :
    Option (Ty Empty p) → Prop
  | none => False
  | some need => Probe.holdsAt c depth need q

private theorem mergeField_observation (c : CastTable) (n : Nat) (q : Probe) (a b : Option Demand) :
    fieldObserves c n q (mergeFieldDemand a b) ↔
      fieldObserves c n q a ∨ fieldObserves c n q b := by
  cases a <;> cases b <;> simp [fieldObserves,mergeFieldDemand,Centers.inter_observes]

private theorem meetField_observation (c : CastTable) (n : Nat) (q : Probe) (a b : Option MonoTy) :
    fieldObserves c n q (meetFieldSupply a b) ↔
      fieldObserves c n q a ∧ fieldObserves c n q b := by
  cases a <;> cases b <;> simp [fieldObserves,meetFieldSupply,Centers.union_observes]

private theorem projected_observes (key : Nat) {p : Polarity} (r : Ty Empty p) :
    ∀ c n q, Probe.holdsAt c n r (.field key q) ↔ fieldObserves c n q (projected key r) := by
  induction r using Ty.rec (motive_2 := fun _ _ => True) (motive_3 := fun _ _ => True)
  all_goals try exact True.intro
  case inter a b ha hb =>
    intro c n q
    exact (Centers.inter_observes.trans (or_congr (ha c n q) (hb c n q))).trans
      (mergeField_observation c n q (projected key a) (projected key b)).symm
  case union a b ha hb =>
    intro c n q
    exact (Centers.union_observes.trans (and_congr (ha c n q) (hb c n q))).trans
      (meetField_observation c n q (projected key a) (projected key b)).symm
  case record =>
    rename_i mode fs _
    cases mode <;> (intro c n q; rw [Ground.readField]; change (∃ t, Ground.fieldAt fs key = some t ∧ _) ↔
          fieldObserves c n q (Ground.fieldAt fs key); cases Ground.fieldAt fs key <;> simp [fieldObserves])
  case never =>
    rename_i mode
    cases mode <;> intro c n q <;> cases n <;> cases q <;> rfl
  case arrow =>
    rename_i mode a b _ _
    cases mode <;> intro c n q <;> cases n <;> rfl
  case tycon =>
    rename_i mode f fs _
    cases mode <;> intro c n q <;> cases fs <;> cases n <;> rfl
  case param =>
    rename_i _ no
    exact Empty.elim no
  all_goals (rename_i mode; cases mode <;> intro c n q <;> cases n <;> rfl)

private def ProjectedValid (key : Nat) {p : Polarity} (r : Ty Empty p) : Prop :=
  match p with
  | .producer => True
  | .demand => r.Valid → ∀ out, projectedDemand key r = some out → out.Valid

private theorem projectedDemand_valid (key : Nat) {p : Polarity} (r : Ty Empty p) :
    ProjectedValid key r := by
  induction r using Ty.rec (motive_2 := fun _ _ => True) (motive_3 := fun _ _ => True)
  all_goals try exact True.intro
  case inter a b ah bh =>
    intro valid out h
    change mergeFieldDemand (projectedDemand key a) (projectedDemand key b) = some out at h
    cases l : projectedDemand key a <;> cases r : projectedDemand key b <;>
      simp only [mergeFieldDemand,l,r] at h
    · cases h
    · exact bh valid.2 _ (r.trans h)
    · exact ah valid.1 _ (l.trans h)
    · cases Option.some.inj h
      exact ⟨ah valid.1 _ l,bh valid.2 _ r⟩
  case record =>
    rename_i mode fs _
    cases mode
    · trivial
    · intro valid t h
      exact PrimitiveCase.closedField_valid fs key t valid h
  case never =>
    rename_i mode
    cases mode
    · trivial
    · intro _ t h
      change some (.never : Demand) = some t at h
      cases Option.some.inj h
      trivial
  case arrow =>
    rename_i mode a b _ _
    cases mode <;> first | trivial | (intro _ _ impossible; contradiction)
  case tycon =>
    rename_i mode f args _
    cases mode <;> first | trivial | (intro _ _ impossible; contradiction)
  case param =>
    rename_i _ no
    exact Empty.elim no
  all_goals (rename_i mode; cases mode <;> first | exact True.intro | (intro _ _ impossible; contradiction))

private theorem required_closed_eq {p : Polarity} (fs : RecordTy Empty p) (key : Nat) :
    Ground.requiredField key fs = Ground.fieldAt fs key := by
  induction fs using RecordTy.rec (motive_1 := fun _ _ => True) (motive_2 := fun _ _ => True)
  all_goals try exact True.intro
  case nil => rfl
  case cons j a tail _ ih =>
    change (if key = j then some a else Ground.requiredField key tail) =
      (if j = key then some a else Ground.fieldAt tail key)
    by_cases eq : key = j
    · subst j
      simp
    · simp [eq,Ne.symm eq,ih]

private theorem forget_record_fields (fs : RecordTy Empty .producer) (valid : fs.Valid) :
    Accepts CastTable.empty (.record fs) (.record .nil) := by
  refine ⟨valid,trivial,?_⟩
  intro n q h
  cases n <;> cases q <;> first | exact h | contradiction

private theorem projection_head_read (key : Nat) (a : Demand) (c : CastTable) (n : Nat)
    (q : Probe) (d : Demand) (hit : projectedDemand key d = some a) :
    Probe.holdsAt c n d (.field key q) ↔ Probe.holdsAt c n a q := by
  have h := projected_observes key d c n q
  simpa only [hit,fieldObserves] using h

private theorem finds_projected_demand (d : Demand) (key : Nat)
    (h : Probe.holdsAt CastTable.empty 0 d (.field key .trivial)) :
    ∃ need, projectedDemand key d = some need := by
  cases seen : projectedDemand key d with
  | none =>
    have impossible := (projected_observes key d CastTable.empty 0 Probe.trivial).mp h
    simp only [seen,fieldObserves] at impossible
  | some t => exact ⟨t,rfl⟩

private def ProjectBelow (key : Nat) {p : Polarity} (s : Ty Empty p) : Prop :=
  match p with
  | .demand => True
  | .producer => ∀ (out : MonoTy), Subtype s (.record (.cons key out .nil)) →
    ∃ pos : MonoTy, projected key s = some pos ∧ Subtype pos out

private theorem projection_below (key : Nat) {p : Polarity} (s : Ty Empty p) :
    ProjectBelow key s := by
  induction s using Ty.rec (motive_2 := fun _ _ => True) (motive_3 := fun _ _ => True)
  all_goals try exact True.intro
  case union l r il ir =>
    intro out lower
    obtain ⟨lp,rp⟩ := (DeferredCase.subtype_union_iff _ _ _).mp lower
    obtain ⟨la,lf,lb⟩ := il out lp
    obtain ⟨ra,rf,rb⟩ := ir out rp
    refine ⟨.union la ra,?_,(DeferredCase.subtype_union_iff _ _ _).mpr ⟨lb,rb⟩⟩
    change meetFieldSupply (projected key l) (projected key r) = some (.union la ra)
    rw [lf,rf]
    rfl
  case record =>
    rename_i mode fs _
    cases mode
    · intro out lower
      have ok : Accepts CastTable.empty out .any :=
        ⟨lower.2.1.1,trivial,Ground.type_any _ _⟩
      have accepts := lower.2.2 _ _ (accepts_single_field CastTable.empty key out .any ok)
      have query : Probe.holdsAt CastTable.empty 0 (.record (.cons key (.any : Demand) .nil)) (.field key .trivial) :=
        (one_field_read _ _ _ _ _).mpr trivial
      obtain ⟨a,found,_⟩ := (Ground.readField fs key CastTable.empty 0 .trivial).mp
        (accepts.2.2 0 (.field key .trivial) query)
      refine ⟨a,found,subtype_field_result fs key a out ?_ lower⟩
      rw [required_closed_eq]
      exact found
    · trivial
  case never =>
    rename_i mode
    cases mode
    · intro out lower
      exact ⟨.never,rfl,never_subtype out lower.2.1.1⟩
    · trivial
  case tycon =>
    rename_i mode f as _
    cases mode
    · cases as <;> intro out lower <;>
        exact (((lower.2.2 _ _ (forget_record_fields _ lower.2.1)).2.2 0 .records trivial)).elim
    · trivial
  case arrow =>
    rename_i mode _ _ _ _
    cases mode
    · intro _ lower
      exact ((lower.2.2 _ _ (forget_record_fields _ lower.2.1)).2.2 0 .records trivial).elim
    · trivial
  case param =>
    rename_i _ no
    exact Empty.elim no
  all_goals (rename_i mode; cases mode <;> first | exact True.intro |
    (intro _ lower; exact ((lower.2.2 _ _ (forget_record_fields _ lower.2.1)).2.2 0 .records trivial).elim))

private theorem projects_lower (key : Nat) (p : MonoTy) (d : Demand) (out : MonoTy)
    (observed : ∀ c, Guarantees c d p) (lower : Subtype p (.record (.cons key out .nil))) :
    ∃ neg : Demand, ∃ pos : MonoTy,
      projectedDemand key d = some neg ∧ (∀ c, Guarantees c neg pos) ∧ Subtype pos out := by
  obtain ⟨pos,seen,sub⟩ := projection_below key p out lower
  have proj (c : CastTable) (n : Nat) (q : Probe) :
      Probe.holdsAt c n p (.field key q) ↔ Probe.holdsAt c n pos q := by
    simpa only [seen,fieldObserves] using projected_observes key p c n q
  obtain ⟨need,found⟩ := finds_projected_demand d key
    (observed CastTable.empty 0 (.field key .trivial)
      ((proj _ _ _).mpr (Ground.trivial_probe _ _ _)))
  exact ⟨need,pos,found,fun c n q h =>
    (projection_head_read key need c n q d found).mp
      (observed c n (.field key q) ((proj c n q).mpr h)),sub⟩

private theorem lambda_projection_field_valid (input : Demand) (key : Nat) (need : Demand)
    (hit : projectedDemand key input = some need) (valid : input.Valid) : need.Valid :=
  projectedDemand_valid key input valid _ hit

private theorem field_implies_record {c : CastTable} {n key : Nat} {q : Probe}
    {p : Polarity} (t : Ty Empty p) :
    Probe.holdsAt c n t (.field key q) → Probe.holdsAt c n t .records := by
  induction t using Ty.rec (motive_2 := fun _ _ => True) (motive_3 := fun _ _ => True)
  all_goals try exact True.intro
  case union a b la lb =>
    intro h
    obtain ⟨av,bv⟩ := Centers.union_observes.mp h
    exact Centers.union_observes.mpr ⟨la av,lb bv⟩
  case inter a b la lb =>
    intro h
    exact Centers.inter_observes.mpr ((Centers.inter_observes.mp h).imp la lb)
  case tycon =>
    rename_i _ _ as _
    cases as <;> cases n <;> intro fail <;> contradiction
  case param =>
    rename_i _ impossible
    exact Empty.elim impossible
  all_goals (cases n <;> first | exact fun _ => True.intro | intro impossible; contradiction)

private theorem record_requirement_of_projection (key : Nat) (input need : Demand)
    (read : projectedDemand key input = some need) (c : CastTable) :
    Guarantees c input (.record (.cons key need .nil)) := by
  intro n q query
  cases q
  case field k test =>
    rw [fieldAtCons] at query
    by_cases eq : key = k
    · subst k
      rw [ite_eq_left rfl] at query
      exact (projection_head_read key need _ n test input read).mpr query
    · rw [ite_eq_right eq] at query
      cases n <;> contradiction
  case records =>
    have observable := (projection_head_read key need c n .trivial input read).mpr
      (Ground.trivial_probe _ _ _)
    exact field_implies_record input observable
  all_goals (first | exact Ground.trivial_probe .. | cases n <;> contradiction)

private theorem from_single_record {key : Nat} {c : CastTable} {d : Demand} {v : MonoTy}
    (h : Guarantees c d v) :
    Guarantees c (.record (.cons key d .nil)) (.record (.cons key v .nil)) := by
  intro n q obs
  cases q <;> try (cases n <;> exact obs)
  case field f probe =>
    rw [fieldAtCons] at obs ⊢
    by_cases eq : key = f
    · simp only [ite_eq_left eq] at obs ⊢
      exact h _ _ obs
    · simp only [ite_eq_right eq] at obs ⊢
      cases n <;> contradiction

private def ProjectionBase (E : List EnumDecl) (Γ : List Binding) (e : Expr)
    {p : Polarity} (t : Ty Empty p) : Prop :=
  match p with
  | .demand => True
  | .producer => ∀ value key, e = .field value key →
      ∃ part, LocalTyping E Γ value (.record (.cons key part .nil)) ∧
        (part = t ∨ Subtype part t)

private theorem away_from_projection {E : List EnumDecl} {Γ : List Binding}
    {e : Expr} {p : Polarity} {t : Ty Empty p}
    (no : ∀ v key, e ≠ .field v key) : ProjectionBase E Γ e t := by
  cases p
  · exact fun v k h => (no v k h).elim
  · trivial

private theorem projection_base {E : List EnumDecl} {Γ : List Binding} {e : Expr}
    {p : Polarity} {t : Ty Empty p} (typed : LocalTyping E Γ e t) : ProjectionBase E Γ e t := by
  induction typed using LocalTyping.rec
    (motive_2 := fun _ {_} _ _ => True) (motive_3 := fun _ _ _ _ => True)
    (motive_4 := fun _ _ _ _ _ => True)
  all_goals try (intros; exact True.intro)
  case field mode _ _ _ field typed _ =>
    cases mode
    · intro _ _ eq
      cases eq
      exact ⟨_,typed,.inl rfl⟩
    · trivial
  case subsume _ _ _ _ _ below ih =>
    intro e k same
    obtain ⟨v,body,prior⟩ := ih e k same
    exact ⟨v,body,.inr (prior.elim (fun eq => eq.symm ▸ below) (fun old => subTrans old below))⟩
  all_goals apply away_from_projection; intro _ _ impossible; contradiction

end LambdaReads

namespace LambdaReads


/-- A path is stored outer read first: after reading the tail, read the head. -/
private def pathExpr : List Nat → Expr
  | [] => .var 0
  | key::rest => .field (pathExpr rest) key

private def pathNeed {a : Type} {p : Polarity} : List Nat → Ty a p → Ty a p
  | [] , endType => endType
  | key::rest , endType => pathNeed rest (.record (.cons key endType .nil))

private def readPath : Expr → Option (List Nat)
  | .var 0 => some []
  | .field inner key => (readPath inner).map (List.cons key)
  | _ => none
termination_by structural e => e

private theorem readPath_exact (e : Expr) (keys : List Nat) (read : readPath e = some keys) :
    pathExpr keys = e := by
  cases e <;> try contradiction
  case var i =>
    cases i
    · cases Option.some.inj read
      rfl
    · contradiction
  case field inner key =>
    obtain ⟨rest,got,rfl⟩ := Option.map_eq_some_iff.mp read
    exact congrArg (fun v => Expr.field v key) (readPath_exact inner rest got)
termination_by structural e

private theorem readPath_written (keys : List Nat) : readPath (pathExpr keys) = some keys := by
  induction keys with
  | nil => rfl
  | cons key rest ih => simp [pathExpr,readPath,ih]

private theorem pathNeed_subst {n : Nat} {p : Polarity} (x : Assignment n)
    (keys : List Nat) (t : Ty (Fin n) p) :
    (pathNeed keys t).subst x = pathNeed keys (t.subst x) := by
  induction keys generalizing t with
  | nil => rfl
  | cons key rest ih =>
    exact ih (.record (.cons key t .nil))

private theorem pathNeed_valid {p : Polarity} (keys : List Nat) (v : Ty Empty p) (hv : v.Valid) :
    (pathNeed keys v).Valid := by
  induction keys generalizing v with
  | nil => exact hv
  | cons key rest ih => exact ih (.record (.cons key v .nil)) ⟨hv,True.intro⟩

private theorem pathNeed_guarantees {p q : Polarity} (keys : List Nat) (c : CastTable)
    {a : Ty Empty p} {b : Ty Empty q} (obs : Guarantees c a b) :
    Guarantees c (pathNeed keys a) (pathNeed keys b) := by
  induction keys generalizing a b with
  | nil => exact obs
  | cons key rest ih =>
    apply ih
    intro n test got
    cases test <;> try (cases n <;> exact got)
    case field label part =>
      rw [fieldAtCons] at got ⊢
      by_cases hit : key = label
      · simp only [ite_eq_left hit] at got ⊢
        exact obs _ _ got
      · simp only [ite_eq_right hit] at got ⊢
        cases n <;> contradiction

private theorem pathTyping {E : List EnumDecl} {Γ : List Binding} {d : Demand}
    (keys : List Nat) (v : MonoTy) (read : LocalTyping E (.parameter d :: Γ) (.var 0) (pathNeed keys v)) :
    LocalTyping E (.parameter d :: Γ) (pathExpr keys) v := by
  induction keys generalizing v with
  | nil => exact read
  | cons key rest ih => exact .field (ih (.record (.cons key v .nil)) read)

mutual
  /-- A written lambda value; each read below is a distinct positive
  observation of the same lexically bound argument. -/
  private inductive Tree where
    | read
    | get (key : Nat) (tail : List Nat)
    | lit (v : Literal)
    | record (fields : Forest)

  private inductive Forest where
    | nil
    | cons (key : Nat) (first : Tree) (rest : Forest)
end

mutual
  private def Tree.expr : Tree → Expr
    | .read => .var 0
    | .get key tail => pathExpr (key::tail)
    | .lit v => .lit v
    | .record fields => .record fields.exprs

  private def Forest.exprs : Forest → List (Nat × Expr)
    | .nil => []
    | .cons key value tail => (key,value.expr) :: tail.exprs
end

mutual
  private def readTree : Expr → Option Tree
    | .var 0 => some .read
    | .field value key => (readPath value).map (Tree.get key)
    | .lit v => some (.lit v)
    | .record fields => (readForest fields).map Tree.record
    | _ => none
  termination_by structural e => e

  private def readForest : List (Nat × Expr) → Option Forest
    | [] => some .nil
    | (key,value)::tail => do
      let h ← readTree value
      let t ← readForest tail
      pure (.cons key h t)
  termination_by structural es => es
end

mutual
  private theorem readTree_exact (input : Expr) (code : Tree)
      (h : readTree input = some code) : code.expr = input := by
    cases input <;> try contradiction
    case var index =>
      cases index
      · cases Option.some.inj h
        rfl
      · contradiction
    case field value key =>
      obtain ⟨keys,read,rfl⟩ := Option.map_eq_some_iff.mp h
      exact congrArg (fun e => Expr.field e key) (readPath_exact value keys read)
    case lit v =>
      cases Option.some.inj h
      rfl
    case record fields =>
      obtain ⟨pack,got,rfl⟩ := Option.map_eq_some_iff.mp h
      exact congrArg Expr.record (readForest_exact fields pack got)
  termination_by structural input

  private theorem readForest_exact (input : List (Nat × Expr)) (code : Forest)
      (h : readForest input = some code) : code.exprs = input := by
    cases input with
    | nil => cases Option.some.inj h; rfl
    | cons entry rest =>
      obtain ⟨key,first⟩ := entry
      obtain ⟨head,headOK,more⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨tail,tailOK,got⟩ := Option.bind_eq_some_iff.mp more
      cases Option.some.inj got
      change (key,head.expr) :: tail.exprs = (key,first) :: rest
      rw [readTree_exact first head headOK,readForest_exact rest tail tailOK]
  termination_by structural input
end

mutual
  private theorem read_written (t : Tree) : readTree t.expr = some t := by
    cases t
    case read => rfl
    case get key tail => simp [Tree.expr,pathExpr,readTree,readPath_written]
    case lit => rfl
    case record f => simp [Tree.expr,readTree,read_written_fields f]
  termination_by structural t

  private theorem read_written_fields (f : Forest) : readForest f.exprs = some f := by
    cases f
    case nil => rfl
    case cons _ tree tail =>
      simp [Forest.exprs,readForest,read_written tree,read_written_fields tail]
  termination_by structural f
end

private structure BodyCode where
  names : Nat
  need : Ty (Fin names) .demand
  value : Ty (Fin names) .producer

private structure FieldCode where
  names : Nat
  need : Ty (Fin names) .demand
  value : RecordTy (Fin names) .producer

private def renameFields {n m : Nat} (f : Fin n → Fin m) (fs : RecordTy (Fin n) .producer) :
    RecordTy (Fin m) .producer :=
  fs.subst (fun _ i => .param (f i))

private theorem subst_renameFields {n m : Nat} (f : Fin n → Fin m) (x : Assignment m)
    (fs : RecordTy (Fin n) .producer) :
    (renameFields f fs).subst x = fs.subst (fun q i => x q (f i)) := by
  have h := Application.subst_rename f x (.record fs)
  exact Ty.record.inj h

private def fieldCons (key : Nat) (a : BodyCode) (b : FieldCode) : FieldCode :=
  let l := Application.left (n := a.names) b.names
  let r := Application.right (m := b.names) a.names
  ⟨a.names + b.names,.inter (Application.rename l a.need) (Application.rename r b.need),
    .cons key (Application.rename l a.value) (renameFields r b.value)⟩

mutual
  private def compile : Tree → BodyCode
    | .read => ⟨1,.param 0,.param 0⟩
    | .get key tail => ⟨1,pathNeed (key::tail) (.param 0),.param 0⟩
    | .lit v => ⟨0,.any,reopenGround (literalType v)⟩
    | .record fields => let pack := compileFields fields; ⟨pack.names,pack.need,.record pack.value⟩

  private def compileFields : Forest → FieldCode
    | .nil => ⟨0,.any,.nil⟩
    | .cons k a b => fieldCons k (compile a) (compileFields b)
end

private def packet (tree : Tree) : Scheme :=
  let shape := compile tree
  ⟨shape.names,[],.arrow shape.need shape.value⟩

private abbrev Meets (d need : Demand) : Prop := ∀ c, Guarantees c d need

private theorem meets_left {d a b : Demand} (h : Meets d (.inter a b)) : Meets d a :=
  fun c n q hq => h c n q (Centers.inter_observes.mpr (.inl hq))

private theorem meets_right {d a b : Demand} (h : Meets d (.inter a b)) : Meets d b :=
  fun c n q hq => h c n q (Centers.inter_observes.mpr (.inr hq))

private theorem meets_join {d a b : Demand} (l : Meets d a) (r : Meets d b) :
    Meets d (.inter a b) :=
  fun c n q hq => (Centers.inter_observes.mp hq).elim (l c n q) (r c n q)

private theorem meets_any (d : Demand) : Meets d .any := by
  intro c n q h
  cases n <;> cases q <;> first | exact Ground.trivial_probe _ _ _ | contradiction

mutual
  private theorem body_sound (tree : Tree) {E : List EnumDecl} {Γ : List Binding} {d : Demand}
      (x : Assignment (compile tree).names) (coh : Coherent x)
      (ok : Meets d ((compile tree).need.subst x)) :
      ((compile tree).need.subst x).Valid ∧ ((compile tree).value.subst x).Valid ∧
        LocalTyping E (.parameter d :: Γ) tree.expr ((compile tree).value.subst x) := by
    cases tree
    case read =>
      let i : Fin (compile Tree.read).names := ⟨0,by change 0 < 1; decide⟩
      have read := coh i
      exact ⟨read.1,read.2.1,.var rfl (.parameter read.2.1
        (fun c n q seen => ok c n q (read.2.2 c n q seen)))⟩
    case get key tail =>
      change Assignment 1 at x
      let i : Fin 1 := 0
      have read := coh i
      change Meets d ((pathNeed (key::tail) (.param i : Ty (Fin 1) .demand)).subst x) at ok
      rw [pathNeed_subst] at ok
      change ((pathNeed (key::tail) (.param i : Ty (Fin 1) .demand)).subst x).Valid ∧
        (x .producer i).Valid ∧ LocalTyping E (.parameter d :: Γ) (pathExpr (key::tail)) (x .producer i)
      rw [pathNeed_subst]
      have accepts : ∀ c, Guarantees c d (pathNeed (key::tail) (x .producer i)) :=
        fun c n q seen => ok c n q (pathNeed_guarantees (key::tail) c (read.2.2 c) n q seen)
      exact ⟨pathNeed_valid _ _ read.1,read.2.1,pathTyping _ _ 
        (.var rfl (.parameter (pathNeed_valid _ _ read.2.1) accepts))⟩
    case lit v =>
      change True ∧ ((reopenGround (literalType v)).subst x).Valid ∧
        LocalTyping E (.parameter d :: Γ) (.lit v) ((reopenGround (literalType v)).subst x)
      rw [reopenGround_subst]
      exact ⟨trivial,literal_valid v,by cases v <;> exact .lit⟩
    case record fields =>
      obtain ⟨need,value,typed⟩ := fields_sound fields x coh ok
      exact ⟨need,value,.record typed⟩
  termination_by structural tree

  private theorem fields_sound (fields : Forest) {E : List EnumDecl} {Γ : List Binding} {d : Demand}
      (x : Assignment (compileFields fields).names) (coh : Coherent x)
      (ok : Meets d ((compileFields fields).need.subst x)) :
      ((compileFields fields).need.subst x).Valid ∧ ((compileFields fields).value.subst x).Valid ∧
        FieldsTyping E (.parameter d :: Γ) fields.exprs ((compileFields fields).value.subst x) := by
    cases fields
    case nil => exact ⟨trivial,trivial,.nil⟩
    case cons key head tail =>
      change Assignment ((compile head).names + (compileFields tail).names) at x
      let l : Fin (compile head).names → Fin ((compile head).names + (compileFields tail).names) :=
        Application.left (compileFields tail).names
      let r : Fin (compileFields tail).names → Fin ((compile head).names + (compileFields tail).names) :=
        Application.right (compile head).names
      let ax : Assignment (compile head).names := fun p i => x p (l i)
      let bx : Assignment (compileFields tail).names := fun p i => x p (r i)
      let lv := ((Application.rename l (compile head).value).subst x)
      let rv := ((renameFields r (compileFields tail).value).subst x)
      let ln := ((Application.rename l (compile head).need).subst x)
      let rn := ((Application.rename r (compileFields tail).need).subst x)
      change Meets d (.inter ln rn) at ok
      change (Ty.inter ln rn).Valid ∧ (RecordTy.cons key lv rv).Valid ∧
        FieldsTyping E (.parameter d :: Γ) ((key,head.expr) :: tail.exprs) (.cons key lv rv)
      have leftRead : Meets d ((compile head).need.subst ax) := by
        simpa only [ln,ax,Application.subst_rename] using meets_left ok
      have rightRead : Meets d ((compileFields tail).need.subst bx) := by
        simpa only [rn,bx,Application.subst_rename] using meets_right ok
      obtain ⟨ad,av,atp⟩ := body_sound head (E := E) (Γ := Γ) ax (fun i => coh (l i)) leftRead
      obtain ⟨bd,bv,btp⟩ := fields_sound tail (E := E) (Γ := Γ) bx (fun i => coh (r i)) rightRead
      dsimp only [ln,rn,lv,rv]
      simp only [Application.subst_rename,subst_renameFields]
      exact ⟨⟨ad,bd⟩,⟨av,bv⟩,.cons atp btp⟩
  termination_by structural fields
end

private theorem packet_sound_local (E : List EnumDecl) (Γ : List Binding) (tree : Tree) (t : MonoTy) (w : (packet tree).Instance t) :
    LocalTyping E Γ (.lam tree.expr) t := by
  obtain ⟨valid,x,coh,_,rfl⟩ := w
  let d := (compile tree).need.subst x
  exact .lam valid.1 (body_sound tree x coh (d := d) (fun _ _ _ h => h)).2.2

private theorem packet_sound (env : Env) (tree : Tree) (t : MonoTy) (w : (packet tree).Instance t) :
    Typing env (.lam tree.expr) t := packet_sound_local env.enums (env.locals.map Binding.signature) tree t w

private theorem packet_live (tree : Tree) : ∃ t, (packet tree).Instance t := by
  let pack := compile tree
  let x := intViews pack.names
  have coh : Coherent x := fun i =>
    let m := ints_mirrored pack.names i
    ⟨m.2.1,m.1,fun c d q h => (m.2.2 c d q).mp h⟩
  have readAll : Meets .never (pack.need.subst x) :=
    fun _ depth q _ => by cases depth <;> cases q <;> trivial
  have shapeProof := body_sound tree (E := []) (Γ := []) x coh readAll
  refine ⟨(packet tree).body.subst x,⟨shapeProof.1,shapeProof.2.1⟩,x,coh,?_,rfl⟩
  intro _ bad
  cases bad

end LambdaReads

namespace LambdaReads

private inductive FieldsBelow : RecordTy Empty .producer → RecordTy Empty .producer → Prop where
  | nil : FieldsBelow .nil .nil
  | cons {key : Nat} {a b : MonoTy} {rest more : RecordTy Empty .producer} :
      Subtype a b → FieldsBelow rest more → FieldsBelow (.cons key a rest) (.cons key b more)

private theorem FieldsBelow.valid {left right : RecordTy Empty .producer}
    (order : FieldsBelow left right) : left.Valid ∧ right.Valid := by
  induction order with
  | nil => exact ⟨trivial,trivial⟩
  | cons sub _ ih => exact ⟨⟨sub.1,ih.1⟩,⟨sub.2.1,ih.2⟩⟩

private theorem FieldsBelow.visible {left right : RecordTy Empty .producer}
    (order : FieldsBelow left right) (key : Nat) (expected : MonoTy)
    (seen : Ground.fieldAt right key = some expected) :
    ∃ t, Ground.fieldAt left key = some t ∧ Subtype t expected := by
  induction order with
  | nil => cases seen
  | @cons k a b lt rt head _ ih =>
    by_cases eq : k = key
    · subst key
      simp only [Ground.fieldAt] at seen ⊢
      cases Option.some.inj seen
      exact ⟨a,rfl,head⟩
    · simp only [Ground.fieldAt,ite_eq_right eq] at seen ⊢
      exact ih seen

/-- First-occurrence field lookup is preserved by the corresponding
field ordering. The side proofs below still check shadowed fields. -/
private theorem record_accept_fieldwise {c : CastTable} {l r : RecordTy Empty .producer}
    {want : RecordTy Empty .demand} (order : FieldsBelow l r)
    (found : Accepts c (.record r) (.record want)) :
    Accepts c (.record l) (.record want) := by
  refine ⟨order.valid.1,found.2.1,?_⟩
  intro n q ask
  have old := found.2.2 n q ask
  cases q <;> try (cases n <;> exact old)
  case field key probe =>
    obtain ⟨need,demanded,probeNeed⟩ := (Ground.readField want key CastTable.empty n probe).mp ask
    obtain ⟨served,lookup,_⟩ := (Ground.readField r key c n probe).mp old
    obtain ⟨value,supply,below⟩ := order.visible key served lookup
    have demandedValid := PrimitiveCase.closedField_valid want key need found.2.1 demanded
    have fits : Accepts c served need := by
      refine ⟨below.2.1,demandedValid,?_⟩
      intro k test needed
      have look := (Ground.readField r key c k test).mp
        (found.2.2 k (.field key test)
          ((Ground.readField want key CastTable.empty k test).mpr ⟨need,demanded,needed⟩))
      obtain ⟨v,x,passed⟩ := look
      rw [lookup] at x
      cases Option.some.inj x
      exact passed
    exact (Ground.readField l key c n probe).mpr
      ⟨value,supply,(below.2.2 c need fits).2.2 n probe probeNeed⟩

private def RecordCovariant (c : CastTable) (a b : RecordTy Empty .producer)
    {p : Polarity} (req : Ty Empty p) : Prop :=
  match p with
  | .producer => True
  | .demand => Accepts c (.record b) req → Accepts c (.record a) req

private theorem record_covariant {c : CastTable} {a b : RecordTy Empty .producer}
    (related : FieldsBelow a b) {p : Polarity} (req : Ty Empty p) :
    RecordCovariant c a b req := by
  induction req using Ty.rec (motive_2 := fun _ _ => True) (motive_3 := fun _ _ => True)
  all_goals try exact True.intro
  case inter l r il ir =>
    intro old
    have hl := il ⟨old.1,old.2.1.1,fun n q h => old.2.2 n q (Centers.inter_observes.mpr (.inl h))⟩
    have hr := ir ⟨old.1,old.2.1.2,fun n q h => old.2.2 n q (Centers.inter_observes.mpr (.inr h))⟩
    exact ⟨related.valid.1,old.2.1,fun n q h =>
      (Centers.inter_observes.mp h).elim (hl.2.2 n q) (hr.2.2 n q)⟩
  case record =>
    rename_i mode fields _
    cases mode
    · trivial
    · exact record_accept_fieldwise related
  case any =>
    rename_i mode
    cases mode
    · trivial
    · intro _
      refine ⟨related.valid.1,trivial,?_⟩
      intro depth probe h
      cases depth <;> cases probe <;> first | exact True.intro | contradiction
  case int =>
    rename_i mode
    cases mode
    · trivial
    · intro old
      exact (old.2.2 0 .int (.inl rfl)).elim
  case bool =>
    rename_i mode
    cases mode
    · trivial
    · intro old
      exact (old.2.2 0 .bool (.inl rfl)).elim
  case unit =>
    rename_i mode
    cases mode
    · trivial
    · intro old
      exact (old.2.2 0 .unit (.inl rfl)).elim
  case never =>
    rename_i mode
    cases mode
    · trivial
    · intro old
      exact (old.2.2 0 .int trivial).elim
  case arrow =>
    rename_i mode domain result _ _
    cases mode
    · trivial
    · intro old
      exact (old.2.2 0 (.call domain .trivial) ⟨trivial,Ground.trivial_probe CastTable.empty 0 result⟩).elim
  case tycon =>
    rename_i mode f as _
    cases mode
    · trivial
    · cases as
      case nil =>
        intro old
        exact (old.2.2 0 (.nominal f) (.inl rfl)).elim
      case cov _ tail =>
        intro old
        exact (old.2.2 0 (.applied f (.covariant :: tail.modes)) ⟨rfl,rfl⟩).elim
      case contra _ tail =>
        intro old
        exact (old.2.2 0 (.applied f (.contravariant :: tail.modes)) ⟨rfl,rfl⟩).elim
      case inv _ _ tail =>
        intro old
        exact (old.2.2 0 (.applied f (.invariant :: tail.modes)) ⟨rfl,rfl⟩).elim
      case unused tail =>
        intro old
        exact (old.2.2 0 (.applied f (.unused :: tail.modes)) ⟨rfl,rfl⟩).elim
  all_goals rename_i _ impossible; exact Empty.elim impossible

private theorem FieldsBelow.subtype {a b : RecordTy Empty .producer} (below : FieldsBelow a b) :
    Subtype (.record a) (.record b) :=
  ⟨below.valid.1,below.valid.2,fun _ req => record_covariant below req⟩

private def RecordBase (E : List EnumDecl) (Γ : List Binding) (e : Expr)
    {p : Polarity} (t : Ty Empty p) : Prop :=
  match p with
  | .demand => True
  | .producer => ∀ es, e = .record es → ∃ fields,
      FieldsTyping E Γ es fields ∧ ((Ty.record fields) = t ∨ Subtype (.record fields) t)

private theorem away_from_record {E : List EnumDecl} {Γ : List Binding} {e : Expr} {p : Polarity}
    {t : Ty Empty p} (no : ∀ fields, e ≠ .record fields) : RecordBase E Γ e t := by
  cases p
  · exact fun es hit => (no es hit).elim
  · trivial

private theorem record_base {E : List EnumDecl} {Γ : List Binding} {e : Expr}
    {p : Polarity} {t : Ty Empty p} (typed : LocalTyping E Γ e t) : RecordBase E Γ e t := by
  induction typed using LocalTyping.rec
    (motive_2 := fun _ {_} _ _ => True) (motive_3 := fun _ _ _ _ => True)
    (motive_4 := fun _ _ _ _ _ => True)
  all_goals try (intros; exact True.intro)
  case record _ fields fs h _ =>
    intro fields' same
    cases same
    exact ⟨fs,h,.inl rfl⟩
  case subsume _ _ _ _ _ below ih =>
    intro fields same
    obtain ⟨fs,described,origin⟩ := ih fields same
    exact ⟨fs,described,.inr (origin.elim (fun eq => eq.symm ▸ below) (fun sub => subTrans sub below))⟩
  all_goals apply away_from_record; intro _ impossible; contradiction

private def LiteralBase (e : Expr) {p : Polarity} (t : Ty Empty p) : Prop :=
  match p with
  | .demand => True
  | .producer => ∀ v, e = .lit v → Subtype (literalType v) t

private theorem away_from_literal {e : Expr} {p : Polarity} {t : Ty Empty p}
    (no : ∀ v, e ≠ .lit v) : LiteralBase e t := by
  cases p
  · exact fun v h => (no v h).elim
  · trivial

private theorem literal_base {E : List EnumDecl} {Γ : List Binding} {e : Expr}
    {p : Polarity} {t : Ty Empty p} (typed : LocalTyping E Γ e t) : LiteralBase e t := by
  induction typed using LocalTyping.rec
    (motive_2 := fun _ {_} _ _ => True) (motive_3 := fun _ _ _ _ => True)
    (motive_4 := fun _ _ _ _ _ => True)
  all_goals try (intros; exact True.intro)
  case lit _ v =>
    intro q same
    cases same
    cases v <;> exact subRefl _ trivial
  case subsume _ _ _ _ _ below ih =>
    exact fun v h => subTrans (ih v h) below
  all_goals apply away_from_literal; intro _ impossible; contradiction

end LambdaReads

namespace LambdaReads

private def joined {n m : Nat} (l : Assignment n) (r : Assignment m) : Assignment (n+m) :=
  fun p i => Fin.addCases (motive := fun _ => Ty Empty p) (l p) (r p) i

private theorem joined_left {n m : Nat} (l : Assignment n) (r : Assignment m)
    (p : Polarity) (i : Fin n) :
    joined l r p (Application.left m i) = l p i :=
  Fin.addCases_left i

private theorem joined_right {n m : Nat} (l : Assignment n) (r : Assignment m)
    (p : Polarity) (i : Fin m) :
    joined l r p (Application.right n i) = r p i :=
  Fin.addCases_right i

private theorem joined_coherent {n m : Nat} (l : Assignment n) (r : Assignment m)
    (left : Coherent l) (right : Coherent r) : Coherent (joined l r) := by
  intro i
  refine Fin.addCases ?_ ?_ i
  · intro k
    change (joined l r .demand (Application.left m k)).Valid ∧
      (joined l r .producer (Application.left m k)).Valid ∧
      ∀ c, Guarantees c (joined l r .demand (Application.left m k))
        (joined l r .producer (Application.left m k))
    simpa only [joined_left] using left k
  · intro k
    change (joined l r .demand (Application.right n k)).Valid ∧
      (joined l r .producer (Application.right n k)).Valid ∧
      ∀ c, Guarantees c (joined l r .demand (Application.right n k))
        (joined l r .producer (Application.right n k))
    simpa only [joined_right] using right k

private theorem fieldCons_subst (key : Nat) (h : BodyCode) (t : FieldCode)
    (x : Assignment h.names) (y : Assignment t.names) :
    ((fieldCons key h t).value.subst (joined x y)) =
      .cons key (h.value.subst x) (t.value.subst y) := by
  change RecordTy.cons key
      ((Application.rename (Application.left t.names) h.value).subst (joined x y))
      ((renameFields (Application.right h.names) t.value).subst (joined x y)) = _
  simp only [Application.subst_rename,subst_renameFields,joined_left,joined_right]

private theorem fieldCons_need_subst (key : Nat) (h : BodyCode) (t : FieldCode)
    (x : Assignment h.names) (y : Assignment t.names) :
    ((fieldCons key h t).need.subst (joined x y)) = .inter (h.need.subst x) (t.need.subst y) := by
  change Ty.inter
      ((Application.rename (Application.left t.names) h.need).subst (joined x y))
      ((Application.rename (Application.right h.names) t.need).subst (joined x y)) = _
  simp only [Application.subst_rename,joined_left,joined_right]

private theorem path_below {E : List EnumDecl} {Γ : List Binding} {d : Demand}
    (keys : List Nat) (dv : d.Valid) (target : MonoTy)
    (typed : LocalTyping E (.parameter d :: Γ) (pathExpr keys) target) :
    ∃ a : Demand, ∃ b : MonoTy, a.Valid ∧ (∀ c, Guarantees c a b) ∧
      Meets d (pathNeed keys a) ∧ Subtype b target := by
  induction keys generalizing target with
  | nil =>
    obtain ⟨v,_,reads,below⟩ := IdentityLambda.parameter_body_base typed d Γ rfl rfl
    exact ⟨d,v,dv,reads,fun _ _ _ h => h,below⟩
  | cons key rest ih =>
    obtain ⟨raw,input,bodyBound⟩ := projection_base typed (pathExpr rest) key rfl
    obtain ⟨neg,pos,nv,seen,previous,recordBelow⟩ := ih (.record (.cons key raw .nil)) input
    obtain ⟨need,ret,read,coherent,outputBelow⟩ := projects_lower key pos neg raw seen recordBelow
    refine ⟨need,ret,lambda_projection_field_valid neg key need read nv,coherent,?_,?_⟩
    · intro c n test hit
      exact previous c n test (pathNeed_guarantees rest c
        (record_requirement_of_projection key neg need read c) n test hit)
    · exact bodyBound.elim (fun eq => eq ▸ outputBelow) (fun lower => subTrans outputBelow lower)

/- Reconstruct an assignment from declarative reads without having
to mirror the entire input as one producer. The demand at every
read is the same original input, while the positive pieces follow
the derivation of the individual occurrences. -/
mutual
  private theorem body_below (tree : Tree) {E : List EnumDecl} {Γ : List Binding}
      {d : Demand} (dv : d.Valid) (target : MonoTy)
      (typed : LocalTyping E (.parameter d :: Γ) tree.expr target) :
      ∃ x : Assignment (compile tree).names, Coherent x ∧
        Meets d ((compile tree).need.subst x) ∧ Subtype ((compile tree).value.subst x) target := by
    cases tree
    case read =>
      obtain ⟨v,vv,reads,below⟩ := IdentityLambda.parameter_body_base typed d Γ rfl rfl
      let x : Assignment 1 := fun p _ =>
        match p with | .producer => v | .demand => d
      exact ⟨x,(fun _ => ⟨dv,vv,reads⟩),(fun _ _ _ h => h),below⟩
    case get key tail =>
      obtain ⟨a,b,av,compat,reads,below⟩ := path_below (key::tail) dv target typed
      let x : Assignment 1 := fun p _ => match p with | .producer => b | .demand => a
      refine ⟨x,(fun _ => ⟨av,below.1,compat⟩),?_,below⟩
      change Meets d ((pathNeed (key::tail) (.param 0 : Ty (Fin 1) .demand)).subst x)
      rw [pathNeed_subst]
      exact reads
    case lit v =>
      let empty : Assignment 0 := fun _ i => Fin.elim0 i
      refine ⟨empty,(fun i => Fin.elim0 i),meets_any d,?_⟩
      change Subtype ((reopenGround (literalType v)).subst empty) target
      rw [reopenGround_subst]
      exact literal_base typed v rfl
    case record fields =>
      obtain ⟨raw,read,bound⟩ := record_base typed fields.exprs rfl
      obtain ⟨x,coh,common,below⟩ := fields_below fields dv raw read
      exact ⟨x,coh,common,bound.elim (fun eq => eq ▸ below.subtype)
        (fun sub => subTrans below.subtype sub)⟩
  termination_by structural tree

  private theorem fields_below (fields : Forest) {E : List EnumDecl} {Γ : List Binding}
      {d : Demand} (dv : d.Valid) (target : RecordTy Empty .producer)
      (typed : FieldsTyping E (.parameter d :: Γ) fields.exprs target) :
      ∃ x : Assignment (compileFields fields).names, Coherent x ∧
        Meets d ((compileFields fields).need.subst x) ∧ FieldsBelow ((compileFields fields).value.subst x) target := by
    cases fields
    case nil =>
      cases typed with
      | nil => exact ⟨(fun _ i => Fin.elim0 i),(fun i => Fin.elim0 i),meets_any d,.nil⟩
    case cons key head tail =>
      cases typed with
      | cons hTyped tTyped =>
        obtain ⟨x,xc,xd,xb⟩ := body_below head dv _ hTyped
        obtain ⟨y,yc,yd,yb⟩ := fields_below tail dv _ tTyped
        refine ⟨joined x y,joined_coherent x y xc yc,?_,?_⟩
        · change Meets d ((fieldCons key (compile head) (compileFields tail)).need.subst (joined x y))
          rw [fieldCons_need_subst]
          exact meets_join xd yd
        · change FieldsBelow ((fieldCons key (compile head) (compileFields tail)).value.subst (joined x y)) _
          rw [fieldCons_subst]
          exact .cons xb yb
  termination_by structural fields
end

private def LambdaBase (E : List EnumDecl) (Γ : List Binding) (e : Expr)
    {p : Polarity} (t : Ty Empty p) : Prop :=
  match p with
  | .demand => True
  | .producer => ∀ b, e = .lam b →
      ∃ a : Demand, ∃ raw : MonoTy, a.Valid ∧ LocalTyping E (.parameter a :: Γ) b raw ∧
        (Ty.arrow a raw = t ∨ Subtype (Ty.arrow a raw) t)

private theorem away_from_lambda {E : List EnumDecl} {Γ : List Binding} {e : Expr}
    {p : Polarity} {t : Ty Empty p} (no : ∀ b, e ≠ .lam b) : LambdaBase E Γ e t := by
  cases p
  · exact fun b hit => (no b hit).elim
  · trivial

private theorem lambda_base {E : List EnumDecl} {Γ : List Binding} {e : Expr}
    {p : Polarity} {t : Ty Empty p} (typed : LocalTyping E Γ e t) : LambdaBase E Γ e t := by
  induction typed using LocalTyping.rec
    (motive_2 := fun _ {_} _ _ => True) (motive_3 := fun _ _ _ _ => True)
    (motive_4 := fun _ _ _ _ _ => True)
  all_goals try (intros; exact True.intro)
  case lam _ inp out _ good body _ =>
    intro b same
    cases same
    exact ⟨inp,out,good,body,.inl rfl⟩
  case subsume _ _ _ _ _ below ih =>
    intro b same
    obtain ⟨inp,out,good,body,prior⟩ := ih b same
    exact ⟨inp,out,good,body,.inr (prior.elim (fun eq => eq.symm ▸ below) (fun old => subTrans old below))⟩
  all_goals apply away_from_lambda; intro _ impossible; contradiction

private theorem packet_principal_local (E : List EnumDecl) (Γ : List Binding) (tree : Tree) (target : MonoTy)
    (typed : LocalTyping E Γ (.lam tree.expr) target) :
    ∃ u, (packet tree).Instance u ∧ Subtype u target := by
  obtain ⟨d,out,dv,read,bound⟩ := lambda_base typed tree.expr rfl
  obtain ⟨x,coh,common,below⟩ := body_below tree dv out read
  let a := (compile tree).need.subst x
  let body := (compile tree).value.subst x
  have av : a.Valid := (body_sound tree (E := E) (Γ := Γ) x coh common).1
  have witness : (packet tree).Instance (.arrow a body) := by
    refine ⟨⟨av,below.1⟩,x,coh,?_,rfl⟩
    intro _ bad
    cases bad
  have inputWeakens : Subtype (.arrow a body) (.arrow d body) :=
    Application.arrow_observation_weakening av dv below.1 below.1
      (common CastTable.empty) (fun _ _ _ h => h)
  have cov := IdentityLambda.arrow_result_subtype d dv below
  have strengthened := subTrans inputWeakens cov
  exact ⟨_,witness,bound.elim (fun eq => eq ▸ strengthened) (fun sub => subTrans strengthened sub)⟩

private theorem packet_principal (env : Env) (tree : Tree) (target : MonoTy)
    (typed : Typing env (.lam tree.expr) target) : ∃ u, (packet tree).Instance u ∧ Subtype u target :=
  packet_principal_local env.enums (env.locals.map Binding.signature) tree target typed

private def otherPacket (body : Expr) : Option Scheme :=
  (readTree body).map packet

private theorem otherPacket_sound (env : Env) (body : Expr) (s : Scheme)
    (read : otherPacket body = some s) :
    (∃ t, s.Instance t) ∧ (∀ t, s.Instance t → Typing env (.lam body) t) ∧ s.bounds = [] := by
  obtain ⟨tree,got,rfl⟩ := Option.map_eq_some_iff.mp read
  have eq := readTree_exact body tree got
  subst body
  exact ⟨packet_live tree,packet_sound env tree,rfl⟩

private theorem otherPacket_principal (env : Env) (body : Expr) (s : Scheme)
    (read : otherPacket body = some s) (t : MonoTy) (typed : Typing env (.lam body) t) :
    ∃ u, s.Instance u ∧ Subtype u t := by
  obtain ⟨tree,got,rfl⟩ := Option.map_eq_some_iff.mp read
  have eq := readTree_exact body tree got
  subst body
  exact packet_principal env tree t typed

end LambdaReads

/-- The body is read on the original lexical path. The parser returns
an independent read slot for each occurrence of the parameter. -/
private def writtenLambda (body : Expr) : Option Scheme :=
  match body with
  | .var 0 => some IdentityLambda.idPacket
  | _ => LambdaReads.otherPacket body

private theorem writtenLambda_sound (env : Env) (body : Expr) (packet : Scheme)
    (emitted : writtenLambda body = some packet) :
    (∃ t, packet.Instance t) ∧ (∀ t, packet.Instance t → Typing env (.lam body) t) ∧ packet.bounds = [] := by
  unfold writtenLambda at emitted
  split at emitted
  · cases Option.some.inj emitted
    exact ⟨IdentityLambda.identity_packet_live,IdentityLambda.identity_packet_sound env,rfl⟩
  · exact LambdaReads.otherPacket_sound env body packet emitted

private theorem writtenLambda_principal (env : Env) (body : Expr) (packet : Scheme)
    (emitted : writtenLambda body = some packet) (target : MonoTy)
    (typed : Typing env (.lam body) target) : ∃ u, packet.Instance u ∧ Subtype u target := by
  unfold writtenLambda at emitted
  split at emitted
  · cases Option.some.inj emitted
    exact IdentityLambda.identity_packet_covers_every_target env target typed
  · exact LambdaReads.otherPacket_principal env body packet emitted target typed

namespace LambdaTower

private def wrap (n : Nat) (e : Expr) : Expr :=
  match n with
  | 0 => e
  | k+1 => .lam (wrap k e)

private def readSpine : Expr → Option (Nat × Nat)
  | .var i => some (0,i)
  | .lam body => (readSpine body).map fun (n,i) => (n+1,i)
  | _ => none
termination_by structural e => e

private theorem readSpine_wrap (n i : Nat) : readSpine (wrap n (.var i)) = some (n,i) := by
  induction n with
  | zero => rfl
  | succ k ih => simp [wrap,readSpine,ih]

private theorem readSpine_exact (e : Expr) (n i : Nat) (h : readSpine e = some (n,i)) :
    e = wrap n (.var i) := by
  cases e <;> try contradiction
  case var k =>
    cases Option.some.inj h
    rfl
  case lam body =>
    obtain ⟨⟨depth,j⟩,read,whole⟩ := Option.map_eq_some_iff.mp h
    cases whole
    exact congrArg Expr.lam (readSpine_exact body _ _ read)
termination_by structural e

private def enters (domains : List Demand) (Γ : List Binding) : List Binding :=
  match domains with
  | [] => Γ
  | d::rest => enters rest (.parameter d :: Γ)

private def arrows (inputs : List Demand) (result : MonoTy) : MonoTy :=
  match inputs with
  | [] => result
  | d::rest => .arrow d (arrows rest result)

/-- Indices are innermost-first, while the arrow spine is outside-in. -/
private def chooseAt (ds : List Demand) (index : Nat) : Option Demand :=
  match ds with
  | [] => none
  | d::rest => if index = rest.length then some d else chooseAt rest index

private theorem chosen_in_bounds (ds : List Demand) (i : Nat) (d : Demand)
    (found : chooseAt ds i = some d) : i < ds.length := by
  induction ds with
  | nil => contradiction
  | cons head tail ih =>
    simp only [chooseAt] at found
    split at found
    · rename_i eq
      simp [eq]
    · have inside := ih found
      simp only [List.length_cons]
      omega

private theorem choose_exists (ds : List Demand) (i : Nat) (inside : i < ds.length) :
    ∃ d, chooseAt ds i = some d := by
  induction ds with
  | nil => simp at inside
  | cons a ds ih =>
    by_cases here : i = ds.length
    · exact ⟨a,by simp [chooseAt,here]⟩
    · have below : i < ds.length := by simp only [List.length_cons] at inside; omega
      obtain ⟨d,found⟩ := ih below
      exact ⟨d,by simpa [chooseAt,here] using found⟩

private theorem chosen_valid (ds : List Demand) (i : Nat) (d : Demand)
    (all : ∀ a ∈ ds, a.Valid) (found : chooseAt ds i = some d) : d.Valid := by
  induction ds with
  | nil => contradiction
  | cons a ds ih =>
    simp only [chooseAt] at found
    split at found
    · cases Option.some.inj found
      exact all _ (.head _)
    · exact ih (fun b mem => all b (.tail _ mem)) found

private theorem enters_external (domains : List Demand) (Γ : List Binding) (j : Nat) :
    (enters domains Γ)[domains.length+j]? = Γ[j]? := by
  induction domains generalizing Γ j with
  | nil => simp [enters]
  | cons d rest ih =>
    have e : (d::rest).length+j = rest.length+(j+1) := by simp only [List.length_cons]; omega
    rw [e]
    change (enters rest (.parameter d::Γ))[rest.length+(j+1)]? = Γ[j]?
    rw [ih]
    rfl

private theorem enters_lookup (domains : List Demand) (Γ : List Binding) (i : Nat) (d : Demand)
    (h : chooseAt domains i = some d) :
    (enters domains Γ)[i]? = some (.parameter d) := by
  induction domains generalizing Γ with
  | nil => contradiction
  | cons a rest ih =>
    simp only [chooseAt] at h
    change (enters rest (.parameter a::Γ))[i]? = some (.parameter d)
    split at h
    · rename_i idx
      cases Option.some.inj h
      subst i
      simpa using (enters_external rest (.parameter d::Γ) 0)
    · exact ih (.parameter a :: Γ) h

private def ParamRead (Γ : List Binding) (e : Expr) {p : Polarity} (t : Ty Empty p) : Prop :=
  match p with
  | .demand => True
  | .producer => ∀ k d, e = .var k → Γ[k]? = some (.parameter d) →
    ∃ p : MonoTy, (∀ c, Guarantees c d p) ∧ Subtype p t

private theorem not_param {Γ : List Binding} {e : Expr} {p : Polarity} {t : Ty Empty p}
    (no : ∀ k, e ≠ .var k) : ParamRead Γ e t := by
  cases p
  · exact fun k _ hit => (no k hit).elim
  · trivial

private theorem parameter_read {E : List EnumDecl} {Γ : List Binding} {e : Expr} {p : Polarity}
    {t : Ty Empty p} (typed : LocalTyping E Γ e t) : ParamRead Γ e t := by
  induction typed using LocalTyping.rec
    (motive_2 := fun _ {_} _ _ => True) (motive_3 := fun _ _ _ _ => True)
    (motive_4 := fun _ _ _ _ _ => True)
  all_goals try (intros; exact True.intro)
  case var mode _ _ b v lookup read _ =>
    cases mode
    · intro k d which hit
      cases which
      have eq : b = .parameter d := Option.some.inj (lookup.symm.trans hit)
      subst b
      cases read with
      | parameter valid observations => exact ⟨v,observations,subRefl _ valid⟩
    · trivial
  case subsume _ _ _ _ _ below ih =>
    intro k d which hit
    obtain ⟨v,obs,prior⟩ := ih k d which hit
    exact ⟨v,obs,subTrans prior below⟩
  all_goals apply not_param; intro _ impossible; contradiction

private theorem tower_describe {E : List EnumDecl} {Γ : List Binding} (n : Nat) (e : Expr)
    (t : MonoTy) (typed : LocalTyping E Γ (wrap n e) t) :
    ∃ ds v, ds.length = n ∧ (∀ d ∈ ds, d.Valid) ∧
      LocalTyping E (enters ds Γ) e v ∧
      (arrows ds v = t ∨ Subtype (arrows ds v) t) := by
  induction n generalizing Γ t with
  | zero =>
    exact ⟨[],t,rfl,(fun _ h => by cases h),typed,.inl rfl⟩
  | succ k ih =>
    obtain ⟨d,out,dv,typedBody,prior⟩ := LambdaReads.lambda_base typed (wrap k e) rfl
    obtain ⟨rest,v,count,valid,inner,small⟩ := ih (Γ := .parameter d :: Γ) out typedBody
    refine ⟨d::rest,v,by simp [count],?_,inner,?_⟩
    · intro a mem
      rcases List.mem_cons.mp mem with rfl | deeper
      · exact dv
      · exact valid a deeper
    · change (Ty.arrow d (arrows rest v) = t ∨ Subtype (.arrow d (arrows rest v)) t)
      rcases small with eq | weak
      · rw [eq]
        exact prior
      · have up := IdentityLambda.arrow_result_subtype d dv weak
        exact .inr (prior.elim (fun same => same ▸ up) (fun later => subTrans up later))

private theorem tower_build {E : List EnumDecl} {Γ : List Binding} (ds : List Demand)
    (valid : ∀ d ∈ ds, d.Valid) (e : Expr) (v : MonoTy)
    (h : LocalTyping E (enters ds Γ) e v) :
    LocalTyping E Γ (wrap ds.length e) (arrows ds v) := by
  induction ds generalizing Γ with
  | nil => exact h
  | cons d rest ih =>
    exact .lam (valid _ (.head _)) (ih (fun _ mem => valid _ (.tail _ mem)) h)

private def template (n index : Nat) : Ty (Fin 1) .producer :=
  match n with
  | 0 => .param 0
  | k+1 => .arrow (if index = k then .param 0 else .any) (template k index)

private def closedTemplate (d : Demand) (n index : Nat) : List Demand :=
  match n with
  | 0 => []
  | k+1 => (if index = k then d else .any)::closedTemplate d k index

private theorem template_closed_length (d : Demand) (n i : Nat) :
    (closedTemplate d n i).length = n := by
  induction n with
  | zero => rfl
  | succ k ih => simp [closedTemplate,ih]

private theorem template_closed_valid (d : Demand) (dv : d.Valid) (n i : Nat) :
    ∀ a ∈ closedTemplate d n i, a.Valid := by
  induction n with
  | zero => intro _ h; cases h
  | succ k ih =>
    intro v h
    change v ∈ (if i=k then d else .any)::closedTemplate d k i at h
    rcases List.mem_cons.mp h with rfl | rest
    · split <;> first | exact dv | trivial
    · exact ih v rest

private theorem template_closed_chosen (d : Demand) (n i : Nat) (inside : i < n) :
    chooseAt (closedTemplate d n i) i = some d := by
  induction n with
  | zero => omega
  | succ k ih =>
    by_cases atHead : i = k
    · simp [closedTemplate,chooseAt,template_closed_length,atHead]
    · have rest : i < k := by omega
      simpa [closedTemplate,chooseAt,template_closed_length,atHead] using ih rest

private theorem template_subst (x : Assignment 1) (n i : Nat) :
    (template n i).subst x = arrows (closedTemplate (x .demand 0) n i) (x .producer 0) := by
  induction n with
  | zero => rfl
  | succ k ih =>
    by_cases here : i = k
    · simp only [template,closedTemplate,arrows,ite_eq_left here,Ty.subst,ih] <;> rfl
    · simp only [template,closedTemplate,arrows,ite_eq_right here,Ty.subst,ih] <;> rfl

private theorem arrows_valid (ds : List Demand) (valid : ∀ d ∈ ds, d.Valid)
    (out : MonoTy) (ov : out.Valid) : (arrows ds out).Valid := by
  induction ds with
  | nil => exact ov
  | cons d rest ih => exact ⟨valid _ (.head _),ih (fun _ h => valid _ (.tail _ h))⟩

private theorem template_below (ds : List Demand) (all : ∀ a ∈ ds, a.Valid)
    (d : Demand) (dv : d.Valid) (i : Nat)
    (same : ∀ picked, chooseAt ds i = some picked → picked = d)
    {a b : MonoTy} (ab : Subtype a b) :
    Subtype (arrows (closedTemplate d ds.length i) a) (arrows ds b) := by
  induction ds with
  | nil => exact ab
  | cons h rest ih =>
    let need := if i = rest.length then d else (Ty.any : Demand)
    have sameRest : ∀ picked, chooseAt rest i = some picked → picked = d := by
      intro q hit
      by_cases here : i = rest.length
      · have small := chosen_in_bounds rest i q hit
        omega
      · exact same q (by simpa [chooseAt,here] using hit)
    have inner := ih (fun a mem => all a (.tail _ mem)) sameRest
    have needValid : need.Valid := by
      dsimp only [need]
      split <;> first | exact dv | trivial
    have hv := all h (.head _)
    have weaker : Guarantees CastTable.empty h need := by
      by_cases here : i = rest.length
      · have chosen : h = d := same h (by simp [chooseAt,here])
        subst h
        dsimp only [need]
        rw [ite_eq_left here]
        exact fun _ _ fact => fact
      · simpa [need,here] using (LambdaReads.meets_any h CastTable.empty)
    have moveInput := Application.arrow_observation_weakening needValid hv inner.1 inner.1
      weaker (fun _ _ _ fact => fact)
    exact subTrans moveInput (IdentityLambda.arrow_result_subtype h hv inner)

private def packet (n i : Nat) : Scheme := ⟨1,[],template n i⟩

private def candidate (body : Expr) : Option Scheme := do
  let (n,i) ← readSpine body
  if i < n+1 then some (packet (n+1) i) else none

private theorem candidate_read {body : Expr} {s : Scheme} (h : candidate body = some s) :
    ∃ n i, i < n+1 ∧ body = wrap n (.var i) ∧ packet (n+1) i = s := by
  obtain ⟨part,read,got⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨n,i⟩ := part
  change (if i < n+1 then some (packet (n+1) i) else none) = some s at got
  split at got
  · rename_i bound
    exact ⟨n,i,bound,readSpine_exact body n i read,Option.some.inj got⟩
  · contradiction

private theorem packet_sound (E : List EnumDecl) (Γ : List Binding) (n i : Nat)
    (inside : i < n) (out : MonoTy) (live : (packet n i).Instance out) :
    LocalTyping E Γ (wrap n (.var i)) out := by
  obtain ⟨_,x,coh,_,rfl⟩ := live
  change Assignment 1 at x
  let name : Fin 1 := 0
  let d := x .demand name
  let v := x .producer name
  let ds := closedTemplate d n i
  change LocalTyping E Γ (wrap n (.var i)) ((template n i).subst x)
  rw [template_subst]
  change LocalTyping E Γ (wrap n (.var i)) (arrows ds v)
  have count : ds.length = n := template_closed_length d n i
  have built := tower_build (E := E) ds (template_closed_valid d (coh name).1 n i) (.var i) v
    (.var (enters_lookup ds Γ i d (template_closed_chosen d n i inside))
      (.parameter (coh name).2.1 (coh name).2.2))
  simpa only [count] using built

private theorem packet_live (n i : Nat) : ∃ out, (packet n i).Instance out := by
  let x : Assignment 1 := intViews 1
  have coh : Coherent x := fun k =>
    let mir := ints_mirrored 1 k
    ⟨mir.2.1,mir.1,fun c d q h => (mir.2.2 c d q).mp h⟩
  refine ⟨(template n i).subst x,?_,x,coh,(fun _ h => by cases h),rfl⟩
  rw [template_subst]
  exact arrows_valid _ (template_closed_valid (x .demand 0) (coh 0).1 n i) _ (coh 0).2.1

private theorem packet_principal (E : List EnumDecl) (Γ : List Binding) (n i : Nat)
    (inside : i < n) (target : MonoTy) (typed : LocalTyping E Γ (wrap n (.var i)) target) :
    ∃ u, (packet n i).Instance u ∧ Subtype u target := by
  obtain ⟨ds,raw,len,valid,read,bound⟩ := tower_describe n (.var i) target typed
  have indexOK : i < ds.length := len ▸ inside
  obtain ⟨d,chosen⟩ := choose_exists ds i indexOK
  have dv := chosen_valid ds i d valid chosen
  obtain ⟨v,obs,below⟩ := parameter_read read i d rfl (enters_lookup ds Γ i d chosen)
  let x : Assignment 1 := fun p _ => match p with | .producer => v | .demand => d
  have coh : Coherent x := fun _ => ⟨dv,below.1,obs⟩
  have moved := template_below ds valid d dv i
    (fun _ found => Option.some.inj (found.symm.trans chosen)) below
  have exactShape : Subtype ((template n i).subst x) (arrows ds raw) := by
    rw [template_subst,← len]
    exact moved
  exact ⟨_,⟨exactShape.1,x,coh,(fun _ none => by cases none),rfl⟩,
    bound.elim (fun eq => eq ▸ exactShape) (fun after => subTrans exactShape after)⟩

private theorem sound (env : Env) (body : Expr) (s : Scheme) (h : candidate body = some s) :
    (∃ t, s.Instance t) ∧ (∀ t, s.Instance t → Typing env (.lam body) t) ∧ s.bounds = [] := by
  obtain ⟨n,i,inside,rfl,rfl⟩ := candidate_read h
  exact ⟨packet_live _ _, (fun _ => packet_sound env.enums _ (n+1) i inside _),rfl⟩

private theorem principal (env : Env) (body : Expr) (s : Scheme)
    (h : candidate body = some s) (t : MonoTy) (typed : Typing env (.lam body) t) :
    ∃ u, s.Instance u ∧ Subtype u t := by
  obtain ⟨n,i,inside,rfl,rfl⟩ := candidate_read h
  exact packet_principal env.enums _ (n+1) i inside t typed

end LambdaTower

namespace LambdaPrefix

private def peel : Expr → Option (Nat × LambdaReads.Tree)
  | .lam inner => (peel inner).map fun (steps,t) => (steps+1,t)
  | v => (LambdaReads.readTree v).map fun t => (0,t)
termination_by structural e => e

private theorem wrap_lam (n : Nat) (e : Expr) :
    LambdaTower.wrap n (.lam e) = .lam (LambdaTower.wrap n e) := by
  induction n with
  | zero => rfl
  | succ n ih => exact congrArg Expr.lam ih

private theorem peel_exact (e : Expr) (n : Nat) (t : LambdaReads.Tree)
    (h : peel e = some (n,t)) : e = LambdaTower.wrap n t.expr := by
  cases e
  case lam body =>
    obtain ⟨⟨k,found⟩,q,whole⟩ := Option.map_eq_some_iff.mp h
    cases whole
    exact congrArg Expr.lam (peel_exact body _ _ q)
  all_goals
    change (LambdaReads.readTree _).map (fun t => (0,t)) = _ at h
    obtain ⟨found,q,whole⟩ := Option.map_eq_some_iff.mp h
    cases whole
    exact (LambdaReads.readTree_exact _ _ q).symm
termination_by structural e

private def ignore {a : Type} (n : Nat) (t : Ty a .producer) : Ty a .producer :=
  match n with
  | 0 => t
  | k+1 => .arrow .any (ignore k t)

private theorem subst_ignore {n : Nat} (x : Assignment n) (k : Nat) (t : Ty (Fin n) .producer) :
    (ignore k t).subst x = ignore k (t.subst x) := by
  induction k with
  | zero => rfl
  | succ k ih => exact congrArg (Ty.arrow .any) ih

private theorem valid_ignore (k : Nat) (p : MonoTy) : (ignore k p).Valid ↔ p.Valid := by
  induction k with
  | zero => rfl
  | succ k ih => exact ⟨fun x => ih.mp x.2,fun p => ⟨trivial,ih.mpr p⟩⟩

private def withPrefix (n : Nat) (s : Scheme) : Scheme :=
  ⟨s.parameters,s.bounds,ignore n s.body⟩

private theorem parameter_lifting (n : Nat) (s : Scheme) (v : MonoTy) (empty : s.bounds = []) :
    (withPrefix n s).Instance v ↔ ∃ u, s.Instance u ∧ ignore n u = v := by
  rcases s with ⟨amount,rowsDef,form⟩
  change rowsDef = [] at empty
  subst rowsDef
  unfold withPrefix
  constructor
  · rintro ⟨vv,x,coh,_,e⟩
    change (ignore n form).subst x = v at e
    rw [subst_ignore] at e
    exact ⟨_,⟨(valid_ignore n _).mp (e.symm ▸ vv),x,coh,(fun _ no => by cases no),rfl⟩,e⟩
  · rintro ⟨u,⟨uv,x,coh,_,eq⟩,rfl⟩
    refine ⟨(valid_ignore n _).mpr uv,x,coh,(fun _ no => by cases no),?_⟩
    change (ignore n form).subst x = _
    rw [subst_ignore,eq]

private theorem weaken_ignored (domains : List Demand) (valid : ∀ d ∈ domains, d.Valid)
    {a b : MonoTy} (sub : Subtype a b) :
    Subtype (ignore domains.length a) (LambdaTower.arrows domains b) := by
  induction domains with
  | nil => exact sub
  | cons d rest ih =>
    have inner := ih (fun v mem => valid v (.tail _ mem))
    have dv := valid d (.head _)
    have lower : Subtype (.arrow .any (ignore rest.length a)) (.arrow d (ignore rest.length a)) :=
      Application.arrow_observation_weakening trivial dv inner.1 inner.1
        (LambdaReads.meets_any d CastTable.empty) (fun _ _ _ h => h)
    exact subTrans lower (IdentityLambda.arrow_result_subtype d dv inner)

private theorem repeated_any (n : Nat) (v : MonoTy) :
    LambdaTower.arrows (List.replicate n (Ty.any : Demand)) v = ignore n v := by
  induction n with
  | zero => rfl
  | succ k ih => exact congrArg (Ty.arrow .any) ih

private def candidate (body : Expr) : Option Scheme := do
  let (n,t) ← peel body
  if 0 < n then some (withPrefix n (LambdaReads.packet t)) else none

private theorem candidate_exact {body : Expr} {s : Scheme} (h : candidate body = some s) :
    ∃ n t, body = LambdaTower.wrap n t.expr ∧ withPrefix n (LambdaReads.packet t) = s := by
  obtain ⟨⟨n,t⟩,written,chosen⟩ := Option.bind_eq_some_iff.mp h
  change (if 0 < n then some (withPrefix n (LambdaReads.packet t)) else none) = some s at chosen
  split at chosen
  · exact ⟨n,t,peel_exact body n t written,Option.some.inj chosen⟩
  · contradiction

private theorem sound (env : Env) (body : Expr) (s : Scheme) (h : candidate body = some s) :
    (∃ v, s.Instance v) ∧ (∀ v, s.Instance v → Typing env (.lam body) v) ∧ s.bounds = [] := by
  obtain ⟨n,t,rfl,rfl⟩ := candidate_exact h
  obtain ⟨u,live⟩ := LambdaReads.packet_live t
  refine ⟨⟨_,(parameter_lifting n _ _ rfl).mpr ⟨u,live,rfl⟩⟩,?_,rfl⟩
  intro v closed
  obtain ⟨w,one,rfl⟩ := (parameter_lifting n _ _ rfl).mp closed
  let ds := List.replicate n (Ty.any : Demand)
  have valid : ∀ d ∈ ds, d.Valid := by
    intro a mem
    have eq := List.eq_of_mem_replicate mem
    subst a
    trivial
  have bodyRead := LambdaReads.packet_sound_local env.enums
    (LambdaTower.enters ds (env.locals.map Binding.signature)) t w one
  have built := LambdaTower.tower_build ds valid (.lam t.expr) w bodyRead
  have len : ds.length = n := List.length_replicate
  have outcome : LambdaTower.arrows ds w = ignore n w := repeated_any n w
  change LocalTyping env.enums (env.locals.map Binding.signature) (.lam (LambdaTower.wrap n t.expr)) (ignore n w)
  simpa only [len,outcome,wrap_lam] using built

private theorem principal (env : Env) (body : Expr) (s : Scheme)
    (h : candidate body = some s) (target : MonoTy) (typed : Typing env (.lam body) target) :
    ∃ u, s.Instance u ∧ Subtype u target := by
  obtain ⟨n,t,rfl,rfl⟩ := candidate_exact h
  change LocalTyping env.enums (env.locals.map Binding.signature) (.lam (LambdaTower.wrap n t.expr)) target at typed
  rw [← wrap_lam] at typed
  obtain ⟨ds,inner,len,valid,read,after⟩ := LambdaTower.tower_describe n (.lam t.expr) target typed
  obtain ⟨a,one,below⟩ := LambdaReads.packet_principal_local _ _ t inner read
  have combined := weaken_ignored ds valid below
  rw [len] at combined
  exact ⟨ignore n a,(parameter_lifting n _ _ rfl).mpr ⟨a,one,rfl⟩,
    after.elim (fun eq => eq ▸ combined) (fun sub => subTrans combined sub)⟩

end LambdaPrefix

namespace LambdaCapture

/-- An outer signature is instantiated independently of the ignored
argument. The body retains all original quantified names, including
shared variables inside its constructor arguments. -/
private def packet (s : Signature) : Scheme :=
  ⟨s.parameters,[],.arrow .any (s.body.toTy .producer)⟩

private def candidate (env : Env) : Expr → Option Scheme
  | .var (i+1) => (env.locals[i]?).map packet
  | _ => none

private theorem candidate_exact {env : Env} {body : Expr} {result : Scheme}
    (got : candidate env body = some result) :
    ∃ i s, body = .var (i+1) ∧ env.locals[i]? = some s ∧ packet s = result := by
  cases body <;> try contradiction
  case var i =>
    cases i with
    | zero => contradiction
    | succ k =>
      obtain ⟨s,hit,eq⟩ := Option.map_eq_some_iff.mp got
      exact ⟨k,s,rfl,hit,eq⟩

private theorem outer_lookup (env : Env) (d : Demand) (i : Nat) (sig : Signature)
    (hit : env.locals[i]? = some sig) :
    (.parameter d :: env.locals.map Binding.signature)[i+1]? = some (.signature sig) := by
  change (env.locals.map Binding.signature)[i]? = _
  rw [List.getElem?_map,hit]
  rfl

private def SignatureRead (Γ : List Binding) (expr : Expr)
    {p : Polarity} (target : Ty Empty p) : Prop :=
  match p with
  | .demand => True
  | .producer => ∀ i sig, expr = .var i → Γ[i]? = some (.signature sig) →
      ∃ t, sig.Instance t ∧ Subtype t target

private theorem away_from_read {Γ : List Binding} {e : Expr}
    {p : Polarity} {t : Ty Empty p} (no : ∀ i, e ≠ .var i) : SignatureRead Γ e t := by
  cases p
  · intro i _ eq
    exact (no i eq).elim
  · trivial

private theorem sig_read_base {E : List EnumDecl} {Γ : List Binding} {e : Expr}
    {p : Polarity} {t : Ty Empty p} (typed : LocalTyping E Γ e t) :
    SignatureRead Γ e t := by
  induction typed using LocalTyping.rec
    (motive_2 := fun _ {_} _ _ => True) (motive_3 := fun _ _ _ _ => True)
    (motive_4 := fun _ _ _ _ _ => True)
  all_goals try (intros; exact True.intro)
  case var mode ctx index b t hit seen _ =>
    cases mode
    · intro k sig same fromSig
      cases same
      have bindingEq : b = .signature sig := Option.some.inj (hit.symm.trans fromSig)
      subst b
      cases seen with
      | signature inst => exact ⟨_,inst,subRefl _ inst.1⟩
    · trivial
  case subsume _ _ _ _ _ below ih =>
    intro k sig same hit
    obtain ⟨v,inst,weak⟩ := ih k sig same hit
    exact ⟨v,inst,subTrans weak below⟩
  all_goals apply away_from_read; intro _ impossible; contradiction

private theorem signature_arrow_instance (s : Signature) (u : MonoTy)
    (w : s.Instance u) : (packet s).Instance (.arrow .any u) := by
  obtain ⟨valid,x,coh,_,rfl⟩ := w
  exact ⟨⟨trivial,valid⟩,x,coh,(fun _ bad => by cases bad),rfl⟩

private theorem from_arrow_instance (s : Signature) (t : MonoTy)
    (w : (packet s).Instance t) : ∃ u, s.Instance u ∧ t = .arrow .any u := by
  obtain ⟨valid,x,coh,_,rfl⟩ := w
  exact ⟨_,⟨valid.2,x,coh,(fun _ bad => by cases bad),rfl⟩,rfl⟩

private theorem sound (env : Env) (body : Expr) (s : Scheme)
    (h : candidate env body = some s) :
    (∃ t, s.Instance t) ∧ (∀ t, s.Instance t → Typing env (.lam body) t) ∧ s.bounds = [] := by
  obtain ⟨i,sig,rfl,hit,rfl⟩ := candidate_exact h
  obtain ⟨_,one⟩ := signature_inhabited sig
  refine ⟨⟨_,signature_arrow_instance sig _ one⟩,?_,rfl⟩
  intro t inst
  obtain ⟨u,live,rfl⟩ := from_arrow_instance sig t inst
  exact .lam trivial (.var (outer_lookup env .any i sig hit) (.signature live))

private theorem principal (env : Env) (body : Expr) (s : Scheme)
    (h : candidate env body = some s) (t : MonoTy) (typed : Typing env (.lam body) t) :
    ∃ v, s.Instance v ∧ Subtype v t := by
  obtain ⟨i,sig,rfl,hit,rfl⟩ := candidate_exact h
  obtain ⟨d,out,dv,read,bound⟩ := LambdaReads.lambda_base typed _ rfl
  obtain ⟨u,live,below⟩ := sig_read_base read (i+1) sig rfl (outer_lookup env d i sig hit)
  have ignored : Subtype (.arrow .any u) (.arrow d u) :=
    Application.arrow_observation_weakening trivial dv below.1 below.1
      (LambdaReads.meets_any d CastTable.empty) (fun _ _ _ h => h)
  have had := subTrans ignored (IdentityLambda.arrow_result_subtype d dv below)
  exact ⟨_,signature_arrow_instance sig _ live,bound.elim (fun eq => eq ▸ had) (fun sub => subTrans had sub)⟩

end LambdaCapture

namespace ScopedLambda

private def topIndex (n : Nat) : Fin (n+1) := ⟨n, Nat.lt_succ_self n⟩

private def order {α : Type} : (n : Nat) → (Fin n → α) → List α
  | 0,_ => []
  | n+1,x => x (topIndex n) :: order n (fun i => x i.castSucc)

private def arrows {α : Type} : (n : Nat) → (Fin n → Ty α .demand) →
    Ty α .producer → Ty α .producer
  | 0,_,out => out
  | n+1,req,out => .arrow (req (topIndex n)) (arrows n (fun i => req i.castSucc) out)

private theorem order_length {α : Type} (n : Nat) (x : Fin n → α) : (order n x).length = n := by
  induction n with
  | zero => rfl
  | succ k ih => simp [order,ih]

private theorem orders_valid (n : Nat) (x : Fin n → Demand) (hv : ∀ i, (x i).Valid) :
    ∀ d ∈ order n x, d.Valid := by
  induction n with
  | zero => intro _ impossible; cases impossible
  | succ k ih =>
    intro d mem
    rcases List.mem_cons.mp mem with rfl | tail
    · exact hv (topIndex k)
    · exact ih _ (fun i => hv i.castSucc) _ tail

private theorem arrows_order (n : Nat) (x : Fin n → Demand) (v : MonoTy) :
    arrows n x v = LambdaTower.arrows (order n x) v := by
  induction n with
  | zero => rfl
  | succ k ih => exact congrArg (Ty.arrow (x (topIndex k))) (ih _)

private theorem arrows_subst {names : Nat} (n : Nat) (x : Assignment names)
    (d : Fin n → Ty (Fin names) .demand) (v : Ty (Fin names) .producer) :
    (arrows n d v).subst x = arrows n (fun i => (d i).subst x) (v.subst x) := by
  induction n with
  | zero => rfl
  | succ k ih => exact congrArg (Ty.arrow ((d (topIndex k)).subst x)) (ih _)

private theorem arrows_valid (n : Nat) (d : Fin n → Demand) (v : MonoTy)
    (dv : ∀ i, (d i).Valid) (vv : v.Valid) : (arrows n d v).Valid := by
  induction n with
  | zero => exact vv
  | succ k ih => exact ⟨dv (topIndex k),ih _ (fun i => dv i.castSucc)⟩

private theorem scoped_lookup {Γ : List Binding} (n : Nat) (ds : Fin n → Demand) (i : Fin n) :
    (LambdaTower.enters (order n ds) Γ)[i.val]? = some (.parameter (ds i)) := by
  induction n generalizing Γ with
  | zero => exact Fin.elim0 i
  | succ k ih =>
    by_cases early : i.val < k
    · let j : Fin k := ⟨i.val,early⟩
      have same : j.castSucc = i := Fin.ext rfl
      have found := ih (Γ := .parameter (ds (topIndex k)) :: Γ) (fun q => ds q.castSucc) j
      rw [same] at found
      exact found
    · have endVal : i.val = k := by omega
      have same : i = topIndex k := Fin.ext endVal
      subst i
      let tail := order k (fun u => ds u.castSucc)
      have len : tail.length = k := order_length k _
      have found := LambdaTower.enters_external tail (.parameter (ds (topIndex k)) :: Γ) 0
      change (LambdaTower.enters tail (.parameter (ds (topIndex k)) :: Γ))[k]? = _
      simpa only [Nat.add_zero,len,List.getElem?_cons_zero] using found

private def writtenDomains : (ds : List Demand) → Fin ds.length → Demand
  | [],i => Fin.elim0 i
  | d::rest,i => if h : i.val < rest.length then writtenDomains rest ⟨i.val,h⟩ else d

private theorem domains_valid (ds : List Demand) (valid : ∀ d ∈ ds, d.Valid) (i : Fin ds.length) :
    (writtenDomains ds i).Valid := by
  induction ds with
  | nil => exact Fin.elim0 i
  | cons d rest ih =>
    simp only [writtenDomains]
    split
    · exact ih (fun a m => valid a (.tail _ m)) _
    · exact valid d (.head _)

private theorem domains_lookup (ds : List Demand) (Γ : List Binding) (i : Fin ds.length) :
    (LambdaTower.enters ds Γ)[i.val]? = some (.parameter (writtenDomains ds i)) := by
  induction ds generalizing Γ with
  | nil => exact Fin.elim0 i
  | cons d rest ih =>
    simp only [writtenDomains]
    split
    · rename_i here
      change (LambdaTower.enters rest (.parameter d :: Γ))[i.val]? = _
      exact ih (.parameter d :: Γ) ⟨i.val,here⟩
    · rename_i last
      have e : i.val = rest.length := by
        have bound := i.isLt
        simp only [List.length_cons] at bound
        omega
      rw [e]
      change (LambdaTower.enters rest (.parameter d :: Γ))[rest.length]? = some (.parameter d)
      simpa only [Nat.add_zero,List.getElem?_cons_zero] using LambdaTower.enters_external rest (.parameter d :: Γ) 0

private theorem last_domain (d : Demand) (rest : List Demand) :
    writtenDomains (d::rest) (topIndex rest.length) = d := by
  simp [writtenDomains,topIndex]

private theorem earlier_domain (d : Demand) (rest : List Demand) (i : Fin rest.length) :
    writtenDomains (d::rest) i.castSucc = writtenDomains rest i := by
  simp [writtenDomains,i.isLt]

private theorem contract (ds : List Demand) (actualValid : ∀ d ∈ ds, d.Valid)
    (needed : Fin ds.length → Demand) (neededValid : ∀ i, (needed i).Valid)
    (promised : ∀ i, Guarantees CastTable.empty (writtenDomains ds i) (needed i))
    {a b : MonoTy} (below : Subtype a b) :
    Subtype (arrows ds.length needed a) (LambdaTower.arrows ds b) := by
  induction ds with
  | nil => exact below
  | cons top tail ih =>
    have inner := ih (fun d mem => actualValid d (.tail _ mem)) (fun i => needed i.castSucc)
      (fun i => neededValid i.castSucc)
      (fun i => by simpa only [earlier_domain] using promised i.castSucc)
    have domain : Guarantees CastTable.empty top (needed (topIndex tail.length)) := by
      simpa only [last_domain] using promised (topIndex tail.length)
    have hv := actualValid top (.head _)
    have weaker := Application.arrow_observation_weakening (neededValid (topIndex tail.length))
      hv inner.1 inner.1 domain (fun _ _ _ h => h)
    exact subTrans weaker (IdentityLambda.arrow_result_subtype top hv inner)

end ScopedLambda


namespace ScopedLambda

private def access (i : Nat) : List Nat → Expr
  | [] => .var i
  | key::rest => .field (access i rest) key

private theorem access_sound {E : List EnumDecl} {Γ : List Binding} (i : Nat)
    (keys : List Nat) (v : MonoTy)
    (read : LocalTyping E Γ (.var i) (LambdaReads.pathNeed keys v)) :
    LocalTyping E Γ (access i keys) v := by
  induction keys generalizing v with
  | nil => exact read
  | cons key rest ih => exact .field (ih (.record (.cons key v .nil)) read)

private theorem access_principal {E : List EnumDecl} {Γ : List Binding} {d : Demand}
    (i : Nat) (keys : List Nat) (dv : d.Valid) (lookup : Γ[i]? = some (.parameter d))
    (target : MonoTy) (typed : LocalTyping E Γ (access i keys) target) :
    ∃ a : Demand, ∃ b : MonoTy, a.Valid ∧ (∀ c, Guarantees c a b) ∧
      LambdaReads.Meets d (LambdaReads.pathNeed keys a) ∧ Subtype b target := by
  induction keys generalizing target with
  | nil =>
    obtain ⟨b,seen,below⟩ := LambdaTower.parameter_read typed i d rfl lookup
    exact ⟨d,b,dv,seen,fun _ _ _ h => h,below⟩
  | cons key rest ih =>
    obtain ⟨raw,inner,later⟩ := LambdaReads.projection_base typed (access i rest) key rfl
    obtain ⟨neg,pos,nv,seen,previous,recordBelow⟩ := ih (.record (.cons key raw .nil)) inner
    obtain ⟨need,ret,read,coherent,outputBelow⟩ :=
      LambdaReads.projects_lower key pos neg raw seen recordBelow
    refine ⟨need,ret,LambdaReads.lambda_projection_field_valid neg key need read nv,coherent,?_,?_⟩
    · intro c n test hit
      exact previous c n test (LambdaReads.pathNeed_guarantees rest c
        (LambdaReads.record_requirement_of_projection key neg need read c) n test hit)
    · exact later.elim (fun eq => eq ▸ outputBelow) (fun after => subTrans outputBelow after)

private def findAccess : Expr → Option (Nat × List Nat)
  | .var i => some (i,[])
  | .field e label => (findAccess e).map fun (i,ks) => (i,label::ks)
  | _ => none
termination_by structural e => e

private theorem findAccess_exact (e : Expr) (i : Nat) (keys : List Nat)
    (h : findAccess e = some (i,keys)) : access i keys = e := by
  cases e <;> try contradiction
  case var j => cases Option.some.inj h; rfl
  case field e label =>
    obtain ⟨⟨j,tail⟩,hit,eq⟩ := Option.map_eq_some_iff.mp h
    cases eq
    exact congrArg (fun u => Expr.field u label) (findAccess_exact e _ _ hit)
termination_by structural e

private theorem findAccess_access (i : Nat) (keys : List Nat) :
    findAccess (access i keys) = some (i,keys) := by
  induction keys with
  | nil => rfl
  | cons key rest ih => simp [access,findAccess,ih]

end ScopedLambda


namespace ScopedLambda

mutual
  private inductive Body (n : Nat) (g : List Signature) where
    | read (index : Fin n) (path : List Nat)
    | capture (index : Fin g.length)
    | literal (v : Literal)
    | record (record : Fields n g)

  private inductive Fields (n : Nat) (g : List Signature) where
    | nil
    | cons (label : Nat) (value : Body n g) (rest : Fields n g)
end

mutual
  private def Body.expr {n : Nat} {g : List Signature} : Body n g → Expr
    | .read i keys => access i.val keys
    | .capture i => .var (n+i.val)
    | .literal v => .lit v
    | .record fs => .record fs.exprs

  private def Fields.exprs {n : Nat} {g : List Signature} : Fields n g → List (Nat × Expr)
    | .nil => []
    | .cons key h t => (key,h.expr) :: t.exprs
end

private def tryRead (n : Nat) (g : List Signature) (e : Expr) : Option (Body n g) := do
  let (i,keys) ← findAccess e
  if h : i < n then some (.read ⟨i,h⟩ keys) else none

private theorem tryRead_exact {n : Nat} {g : List Signature} {e : Expr} {b : Body n g} (h : tryRead n g e = some b) :
    b.expr = e := by
  obtain ⟨⟨i,keys⟩,got,chosen⟩ := Option.bind_eq_some_iff.mp h
  change (if h : i < n then some (.read ⟨i,h⟩ keys : Body n g) else none) = some b at chosen
  split at chosen
  · cases Option.some.inj chosen
    exact findAccess_exact e i keys got
  · contradiction

private def openName (n : Nat) (g : List Signature) (i : Nat) : Option (Body n g) :=
  if here : i < n then some (.read ⟨i,here⟩ [])
  else if there : i - n < g.length then some (.capture ⟨i-n,there⟩) else none

private theorem openName_exact {n : Nat} {g : List Signature} {i : Nat} {b : Body n g}
    (h : openName n g i = some b) : b.expr = Expr.var i := by
  unfold openName at h
  split at h
  · cases Option.some.inj h
    rfl
  · rename_i here
    split at h
    · cases Option.some.inj h
      have idx : n + (i-n) = i := by omega
      exact congrArg Expr.var idx
    · contradiction

mutual
  private def parseBody (n : Nat) (g : List Signature) : Expr → Option (Body n g)
    | .var i => openName n g i
    | .lit l => some (.literal l)
    | .record fs => (parseFields n g fs).map Body.record
    | e => tryRead n g e
  termination_by structural e => e

  private def parseFields (n : Nat) (g : List Signature) : List (Nat × Expr) → Option (Fields n g)
    | [] => some .nil
    | (key,head)::tail => do
      let h ← parseBody n g head
      let t ← parseFields n g tail
      pure (.cons key h t)
  termination_by structural fs => fs
end

mutual
  private theorem parseBody_exact (n : Nat) (g : List Signature) (e : Expr) (b : Body n g)
      (h : parseBody n g e = some b) : b.expr = e := by
    cases e
    case var index => exact openName_exact h
    case lit value => cases Option.some.inj h; rfl
    case record values =>
      obtain ⟨fs,got,rfl⟩ := Option.map_eq_some_iff.mp h
      exact congrArg Expr.record (parseFields_exact n g values fs got)
    all_goals exact tryRead_exact h
  termination_by structural e

  private theorem parseFields_exact (n : Nat) (g : List Signature) (es : List (Nat × Expr)) (fs : Fields n g)
      (h : parseFields n g es = some fs) : fs.exprs = es := by
    cases es with
    | nil => cases Option.some.inj h; rfl
    | cons entry tail =>
      obtain ⟨label,body⟩ := entry
      obtain ⟨first,read,more⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨rest,restOK,got⟩ := Option.bind_eq_some_iff.mp more
      cases Option.some.inj got
      change (label,first.expr)::rest.exprs = (label,body)::tail
      rw [parseBody_exact n g body first read,parseFields_exact n g tail rest restOK]
  termination_by structural es
end

private structure BodyPlan (n : Nat) where
  names : Nat
  demands : Fin n → Ty (Fin names) .demand
  value : Ty (Fin names) .producer

private structure FieldPlan (n : Nat) where
  names : Nat
  demands : Fin n → Ty (Fin names) .demand
  value : RecordTy (Fin names) .producer

private def oneDemand {n : Nat} (binder : Fin n) (keys : List Nat) (atSlot : Fin n) :
    Ty (Fin 1) .demand :=
  if atSlot = binder then LambdaReads.pathNeed keys (.param 0) else .any

private def consPlan {n : Nat} (key : Nat) (head : BodyPlan n) (tail : FieldPlan n) :
    FieldPlan n :=
  let l := Application.left (n := head.names) tail.names
  let r := Application.right (m := tail.names) head.names
  ⟨head.names+tail.names,
   fun i => .inter (Application.rename l (head.demands i)) (Application.rename r (tail.demands i)),
   .cons key (Application.rename l head.value) (LambdaReads.renameFields r tail.value)⟩

mutual
  private def bodyPlan {n : Nat} {g : List Signature} : Body n g → BodyPlan n
    | .read j keys => ⟨1,oneDemand j keys,.param 0⟩
    | .capture j =>
      let sig := g[j]
      ⟨sig.parameters,fun _ => .any,sig.body.toTy .producer⟩
    | .literal v => ⟨0,fun _ => .any,reopenGround (literalType v)⟩
    | .record fs => let t := fieldPlan fs; ⟨t.names,t.demands,.record t.value⟩

  private def fieldPlan {n : Nat} {g : List Signature} : Fields n g → FieldPlan n
    | .nil => ⟨0,fun _ => .any,.nil⟩
    | .cons key head tail => consPlan key (bodyPlan head) (fieldPlan tail)
end

private def pack {n : Nat} {g : List Signature} (b : Body n g) : Scheme :=
  let p := bodyPlan b
  ⟨p.names,[],arrows n p.demands p.value⟩

end ScopedLambda


namespace ScopedLambda

private abbrev Fits {n names : Nat} (available : Fin n → Demand)
    (want : Fin n → Ty (Fin names) .demand) (x : Assignment names) : Prop :=
  ∀ j, LambdaReads.Meets (available j) ((want j).subst x)

private abbrev HasBindings {n : Nat} (Γ : List Binding) (d : Fin n → Demand) : Prop :=
  ∀ i : Fin n, Γ[i.val]? = some (.parameter (d i))

private abbrev HasSignatures (Γ : List Binding) (n : Nat) (g : List Signature) : Prop :=
  ∀ i : Fin g.length, Γ[n+i.val]? = some (.signature g[i])

private theorem signatures_from_scope (g : List Signature) (ds : List Demand) :
    HasSignatures (LambdaTower.enters ds (g.map Binding.signature)) ds.length g := by
  intro i
  rw [LambdaTower.enters_external,List.getElem?_map]
  change (g[i.val]?).map Binding.signature = _
  have got : g[i.val]? = some g[i] := List.getElem?_eq_getElem i.isLt
  rw [got]
  rfl

private theorem ordered_signatures (g : List Signature) (n : Nat) (d : Fin n → Demand) :
    HasSignatures (LambdaTower.enters (order n d) (g.map Binding.signature)) n g := by
  have a := signatures_from_scope g (order n d)
  unfold HasSignatures at a ⊢
  rwa [order_length] at a

private theorem oneDemand_same {n : Nat} (i : Fin n) (keys : List Nat) (x : Assignment 1) :
    (oneDemand i keys i).subst x = LambdaReads.pathNeed keys (x .demand 0) := by
  simp [oneDemand,LambdaReads.pathNeed_subst,Ty.subst]

private theorem oneDemand_other {n : Nat} (i j : Fin n) (keys : List Nat) (x : Assignment 1)
    (other : i ≠ j) : (oneDemand j keys i).subst x = .any := by
  simp [oneDemand,other,Ty.subst]

private theorem access_valid_need {n : Nat} (i j : Fin n) (keys : List Nat) (x : Assignment 1)
    (coh : Coherent x) : ((oneDemand j keys i).subst x).Valid := by
  by_cases h : i = j
  · subst j
    rw [oneDemand_same]
    exact LambdaReads.pathNeed_valid _ _ (coh 0).1
  · rw [oneDemand_other i j keys x h]
    trivial

mutual
  private theorem body_sound {n : Nat} {g : List Signature} (b : Body n g) {E : List EnumDecl} {Γ : List Binding}
      {d : Fin n → Demand} (look : HasBindings Γ d) (outer : HasSignatures Γ n g)
      (x : Assignment (bodyPlan b).names) (coh : Coherent x) (ok : Fits d (bodyPlan b).demands x)
      (vv : ((bodyPlan b).value.subst x).Valid) :
      (∀ i, ((bodyPlan b).demands i |>.subst x).Valid) ∧ ((bodyPlan b).value.subst x).Valid ∧
        LocalTyping E Γ b.expr ((bodyPlan b).value.subst x) := by
    cases b
    case read j keys =>
      change Assignment 1 at x
      change @Coherent 1 x at coh
      have sees := ok j
      change LambdaReads.Meets (d j) ((oneDemand j keys j).subst x) at sees
      rw [oneDemand_same] at sees
      have seen : ∀ c, Guarantees c (d j) (LambdaReads.pathNeed keys (x .producer 0)) :=
        fun c depth q h => sees c depth q
          (LambdaReads.pathNeed_guarantees keys c ((coh 0).2.2 c) depth q h)
      exact ⟨fun i => access_valid_need i j keys x coh,(coh 0).2.1,
        access_sound j.val keys (x .producer 0)
          (.var (look j) (.parameter (LambdaReads.pathNeed_valid _ _ (coh 0).2.1) seen))⟩
    case capture i =>
      let sig := g[i]
      change Assignment sig.parameters at x
      change ((sig.body.toTy .producer).subst x).Valid at vv
      have one : sig.Instance ((sig.body.toTy .producer).subst x) :=
        ⟨vv,x,coh,(fun _ h => by cases h),rfl⟩
      exact ⟨fun _ => trivial,vv,.var (outer i) (.signature one)⟩
    case literal v =>
      change (∀ _ : Fin n, True) ∧ ((reopenGround (literalType v)).subst x).Valid ∧
        LocalTyping E Γ (.lit v) ((reopenGround (literalType v)).subst x)
      rw [reopenGround_subst]
      exact ⟨fun _ => trivial,literal_valid v,by cases v <;> exact .lit⟩
    case record fs =>
      obtain ⟨need,value,typed⟩ := fields_sound fs look outer x coh ok vv
      exact ⟨need,value,.record typed⟩
  termination_by structural b

  private theorem fields_sound {n : Nat} {g : List Signature} (fs : Fields n g) {E : List EnumDecl} {Γ : List Binding}
      {d : Fin n → Demand} (look : HasBindings Γ d) (outer : HasSignatures Γ n g)
      (x : Assignment (fieldPlan fs).names) (coh : Coherent x) (ok : Fits d (fieldPlan fs).demands x)
      (vv : ((fieldPlan fs).value.subst x).Valid) :
      (∀ i, ((fieldPlan fs).demands i |>.subst x).Valid) ∧ ((fieldPlan fs).value.subst x).Valid ∧
        FieldsTyping E Γ fs.exprs ((fieldPlan fs).value.subst x) := by
    cases fs
    case nil => exact ⟨fun _ => trivial,trivial,.nil⟩
    case cons key b rest =>
      change Assignment ((bodyPlan b).names+(fieldPlan rest).names) at x
      let l : Fin (bodyPlan b).names → Fin ((bodyPlan b).names+(fieldPlan rest).names) :=
        Application.left (fieldPlan rest).names
      let r : Fin (fieldPlan rest).names → Fin ((bodyPlan b).names+(fieldPlan rest).names) :=
        Application.right (bodyPlan b).names
      let ax : Assignment (bodyPlan b).names := fun p i => x p (l i)
      let bx : Assignment (fieldPlan rest).names := fun p i => x p (r i)
      let ln (i : Fin n) := (Application.rename l ((bodyPlan b).demands i)).subst x
      let rn (i : Fin n) := (Application.rename r ((fieldPlan rest).demands i)).subst x
      let lv := (Application.rename l (bodyPlan b).value).subst x
      let rv := (LambdaReads.renameFields r (fieldPlan rest).value).subst x
      change ∀ i, LambdaReads.Meets (d i) (.inter (ln i) (rn i)) at ok
      have ql : Fits d (bodyPlan b).demands ax := fun i => by
        simpa only [ln,ax,Application.subst_rename] using LambdaReads.meets_left (ok i)
      have qr : Fits d (fieldPlan rest).demands bx := fun i => by
        simpa only [rn,bx,Application.subst_rename] using LambdaReads.meets_right (ok i)
      change (RecordTy.cons key lv rv).Valid at vv
      have aval : ((bodyPlan b).value.subst ax).Valid := by
        simpa only [lv,ax,Application.subst_rename] using vv.1
      have bval : ((fieldPlan rest).value.subst bx).Valid := by
        simpa only [rv,bx,LambdaReads.subst_renameFields] using vv.2
      obtain ⟨av,ap,ht⟩ := body_sound b (E := E) look outer ax (fun i => coh (l i)) ql aval
      obtain ⟨bv,bp,bt⟩ := fields_sound rest (E := E) look outer bx (fun i => coh (r i)) qr bval
      change (∀ i, (Ty.inter (ln i) (rn i)).Valid) ∧ (RecordTy.cons key lv rv).Valid ∧
        FieldsTyping E Γ ((key,b.expr)::rest.exprs) (.cons key lv rv)
      dsimp only [ln,rn,lv,rv]
      simp only [Application.subst_rename,LambdaReads.subst_renameFields]
      exact ⟨fun i => ⟨av i,bv i⟩,⟨ap,bp⟩,.cons ht bt⟩
  termination_by structural fs
end

private theorem valid_arrows (n : Nat) (d : Fin n → Demand) (out : MonoTy) :
    (arrows n d out).Valid → out.Valid := by
  induction n with
  | zero => exact fun h => h
  | succ k ih => exact fun h => ih _ h.2

private theorem packet_sound {n : Nat} {g : List Signature} (E : List EnumDecl) (b : Body n g)
    (t : MonoTy) (one : (pack b).Instance t) :
    LocalTyping E (g.map Binding.signature) (LambdaTower.wrap n b.expr) t := by
  obtain ⟨valid,x,coh,_,rfl⟩ := one
  change Assignment (bodyPlan b).names at x
  let d : Fin n → Demand := fun i => ((bodyPlan b).demands i).subst x
  let out := ((bodyPlan b).value).subst x
  change LocalTyping E (g.map Binding.signature) (LambdaTower.wrap n b.expr)
    ((arrows n (bodyPlan b).demands (bodyPlan b).value).subst x)
  change ((arrows n (bodyPlan b).demands (bodyPlan b).value).subst x).Valid at valid
  rw [arrows_subst] at valid
  rw [arrows_subst]
  change LocalTyping E (g.map Binding.signature) (LambdaTower.wrap n b.expr) (arrows n d out)
  have uv : out.Valid := valid_arrows n d out valid
  obtain ⟨dv,_,bodyTyped⟩ := body_sound b (E := E)
    (fun i => scoped_lookup (Γ := g.map Binding.signature) n d i)
    (ordered_signatures g n d) x coh (fun _ _ _ _ h => h) uv
  have built := LambdaTower.tower_build (order n d) (orders_valid n d dv) b.expr out bodyTyped
  have len := order_length n d
  rw [arrows_order]
  simpa only [len] using built

mutual
  private theorem int_body_valid {n : Nat} {g : List Signature} (b : Body n g) :
      ((bodyPlan b).value.subst (intViews (bodyPlan b).names)).Valid := by
    cases b
    case read => trivial
    case literal v =>
      change ((reopenGround (literalType v)).subst (intViews 0)).Valid
      rw [reopenGround_subst]
      exact literal_valid v
    case capture j =>
      let sig := g[j]
      exact (annotation_mirrored (intViews sig.parameters) (ints_mirrored sig.parameters) sig.body).1
    case record fs => exact int_fields_valid fs
  termination_by structural b

  private theorem int_fields_valid {n : Nat} {g : List Signature} (fs : Fields n g) :
      ((fieldPlan fs).value.subst (intViews (fieldPlan fs).names)).Valid := by
    cases fs
    case nil => trivial
    case cons key head tail =>
      let l := Application.left (n := (bodyPlan head).names) (fieldPlan tail).names
      let r := Application.right (m := (fieldPlan tail).names) (bodyPlan head).names
      let x := intViews ((bodyPlan head).names + (fieldPlan tail).names)
      change (RecordTy.cons key ((Application.rename l (bodyPlan head).value).subst x)
        ((LambdaReads.renameFields r (fieldPlan tail).value).subst x)).Valid
      simp only [Application.subst_rename,LambdaReads.subst_renameFields]
      exact ⟨int_body_valid head,int_fields_valid tail⟩
  termination_by structural fs
end

private theorem packet_live {n : Nat} {g : List Signature} (b : Body n g) : ∃ t, (pack b).Instance t := by
  let x := intViews (bodyPlan b).names
  have coh : Coherent x := fun i =>
    let m := ints_mirrored (bodyPlan b).names i
    ⟨m.2.1,m.1,fun c d q h => (m.2.2 c d q).mp h⟩
  let d : Fin n → Demand := fun i => ((bodyPlan b).demands i).subst x
  have reads : Fits (fun _ => .never) (bodyPlan b).demands x :=
    fun _ _ k p _ => by cases k <;> cases p <;> trivial
  obtain ⟨dv,vv,_⟩ := body_sound b (E := [])
    (fun i => scoped_lookup (Γ := g.map Binding.signature) n (fun _ => .never) i)
    (ordered_signatures g n (fun _ => .never)) x coh reads (int_body_valid b)
  refine ⟨(pack b).body.subst x,?_,x,coh,(fun _ no => by cases no),rfl⟩
  change ((arrows n (bodyPlan b).demands (bodyPlan b).value).subst x).Valid
  rw [arrows_subst]
  exact arrows_valid n d _ dv vv

end ScopedLambda


namespace ScopedLambda

private theorem cons_value {n : Nat} (key : Nat) (h : BodyPlan n) (t : FieldPlan n)
    (x : Assignment h.names) (y : Assignment t.names) :
    ((consPlan key h t).value.subst (LambdaReads.joined x y)) =
      .cons key (h.value.subst x) (t.value.subst y) := by
  change RecordTy.cons key
      ((Application.rename (Application.left t.names) h.value).subst (LambdaReads.joined x y))
      ((LambdaReads.renameFields (Application.right h.names) t.value).subst (LambdaReads.joined x y)) = _
  simp only [Application.subst_rename,LambdaReads.subst_renameFields,
    LambdaReads.joined_left,LambdaReads.joined_right]

private theorem cons_needs {n : Nat} (key : Nat) (h : BodyPlan n) (t : FieldPlan n)
    (x : Assignment h.names) (y : Assignment t.names) (i : Fin n) :
    (((consPlan key h t).demands i).subst (LambdaReads.joined x y)) =
      .inter ((h.demands i).subst x) ((t.demands i).subst y) := by
  change Ty.inter
      ((Application.rename (Application.left t.names) (h.demands i)).subst (LambdaReads.joined x y))
      ((Application.rename (Application.right h.names) (t.demands i)).subst (LambdaReads.joined x y)) = _
  simp only [Application.subst_rename,LambdaReads.joined_left,LambdaReads.joined_right]

mutual
  private theorem body_principal {n : Nat} {g : List Signature} (b : Body n g) {E : List EnumDecl} {Γ : List Binding}
      {d : Fin n → Demand} (look : HasBindings Γ d) (outer : HasSignatures Γ n g) (dv : ∀ i, (d i).Valid) (target : MonoTy)
      (typed : LocalTyping E Γ b.expr target) :
      ∃ x : Assignment (bodyPlan b).names, Coherent x ∧
        Fits d (bodyPlan b).demands x ∧ Subtype ((bodyPlan b).value.subst x) target := by
    cases b
    case read j keys =>
      obtain ⟨a,b,av,seen,fit,below⟩ := access_principal j.val keys (dv j) (look j) target typed
      let x : Assignment 1 := fun p _ => match p with | .producer => b | .demand => a
      refine ⟨x,fun _ => ⟨av,below.1,seen⟩,?_,below⟩
      intro i
      change LambdaReads.Meets (d i) ((oneDemand j keys i).subst x)
      by_cases same : i = j
      · subst i
        rw [oneDemand_same]
        exact fit
      · rw [oneDemand_other i j keys x same]
        exact LambdaReads.meets_any _
    case capture i =>
      let sig := g[i]
      obtain ⟨u,one,below⟩ := LambdaCapture.sig_read_base typed (n+i.val) sig rfl (outer i)
      obtain ⟨_,x,coh,_,rfl⟩ := one
      exact ⟨x,coh,fun j => LambdaReads.meets_any (d j),below⟩
    case literal v =>
      let empty : Assignment 0 := fun _ i => Fin.elim0 i
      refine ⟨empty,(fun i => Fin.elim0 i),fun i => LambdaReads.meets_any (d i),?_⟩
      change Subtype ((reopenGround (literalType v)).subst empty) target
      rw [reopenGround_subst]
      exact LambdaReads.literal_base typed v rfl
    case record fs =>
      obtain ⟨raw,read,after⟩ := LambdaReads.record_base typed fs.exprs rfl
      obtain ⟨x,coh,fit,below⟩ := fields_principal fs look outer dv raw read
      exact ⟨x,coh,fit,after.elim (fun eq => eq ▸ below.subtype) (fun h => subTrans below.subtype h)⟩
  termination_by structural b

  private theorem fields_principal {n : Nat} {g : List Signature} (fs : Fields n g) {E : List EnumDecl} {Γ : List Binding}
      {d : Fin n → Demand} (look : HasBindings Γ d) (outer : HasSignatures Γ n g) (dv : ∀ i, (d i).Valid)
      (target : RecordTy Empty .producer) (typed : FieldsTyping E Γ fs.exprs target) :
      ∃ x : Assignment (fieldPlan fs).names, Coherent x ∧ Fits d (fieldPlan fs).demands x ∧
        LambdaReads.FieldsBelow ((fieldPlan fs).value.subst x) target := by
    cases fs
    case nil =>
      cases typed
      exact ⟨fun _ j => Fin.elim0 j,fun j => Fin.elim0 j,
        fun i => LambdaReads.meets_any (d i),.nil⟩
    case cons key head tail =>
      cases typed with
      | cons headTyped tailTyped =>
        obtain ⟨x,xc,xfit,xbelow⟩ := body_principal head look outer dv _ headTyped
        obtain ⟨y,yc,yfit,ybelow⟩ := fields_principal tail look outer dv _ tailTyped
        let mix := LambdaReads.joined x y
        refine ⟨mix,LambdaReads.joined_coherent x y xc yc,?_,?_⟩
        · intro i
          change LambdaReads.Meets (d i)
            ((((consPlan key (bodyPlan head) (fieldPlan tail)).demands i)).subst mix)
          rw [cons_needs]
          exact LambdaReads.meets_join (xfit i) (yfit i)
        · change LambdaReads.FieldsBelow ((consPlan key (bodyPlan head) (fieldPlan tail)).value.subst mix) _
          rw [cons_value]
          exact .cons xbelow ybelow
  termination_by structural fs
end

private theorem packet_principal {n : Nat} {g : List Signature} (E : List EnumDecl) (b : Body n g)
    (t : MonoTy) (typed : LocalTyping E (g.map Binding.signature) (LambdaTower.wrap n b.expr) t) :
    ∃ u, (pack b).Instance u ∧ Subtype u t := by
  obtain ⟨ds,raw,len,valid,read,after⟩ := LambdaTower.tower_describe n b.expr t typed
  subst n
  let d := writtenDomains ds
  have look : HasBindings (LambdaTower.enters ds (g.map Binding.signature)) d :=
    domains_lookup ds (g.map Binding.signature)
  have outer := signatures_from_scope g ds
  obtain ⟨x,coh,fit,below⟩ := body_principal b look outer (domains_valid ds valid) raw read
  let req := fun i => ((bodyPlan b).demands i).subst x
  let out := ((bodyPlan b).value.subst x)
  obtain ⟨dv,_,_⟩ := body_sound b (E := E) look outer x coh fit below.1
  have stronger : Subtype (arrows ds.length req out) (LambdaTower.arrows ds raw) :=
    contract ds valid req dv (fun i => fit i CastTable.empty) below
  have instance_of : (pack b).Instance (arrows ds.length req out) := by
    refine ⟨stronger.1,x,coh,(fun _ no => by cases no),?_⟩
    change (arrows ds.length (bodyPlan b).demands (bodyPlan b).value).subst x = _
    rw [arrows_subst]
  exact ⟨_,instance_of,after.elim (fun same => same ▸ stronger) (fun sub => subTrans stronger sub)⟩

end ScopedLambda


namespace ScopedLambda

private def peel : Expr → Nat × Expr
  | .lam b => let (n,body) := peel b; (n+1,body)
  | e => (0,e)
termination_by structural e => e

private theorem peel_shape (e : Expr) : e = LambdaTower.wrap (peel e).1 (peel e).2 := by
  cases e
  case lam b => exact congrArg Expr.lam (peel_shape b)
  all_goals rfl
termination_by structural e

private def package (g : List Signature) : Nat × Expr → Option Scheme
  | (n,e) => (parseBody (n+1) g e).map pack

private def candidate (g : List Signature) (body : Expr) : Option Scheme := package g (peel body)

private theorem candidate_exact {g : List Signature} {body : Expr} {s : Scheme} (h : candidate g body = some s) :
    ∃ (n : Nat) (b : Body (n+1) g), Expr.lam body = LambdaTower.wrap (n+1) b.expr ∧ pack b = s := by
  have shape := peel_shape body
  rcases hit : peel body with ⟨n,e⟩
  rw [hit] at shape
  have chosen : (parseBody (n+1) g e).map pack = some s := by
    change package g (peel body) = some s at h
    rw [hit] at h
    exact h
  obtain ⟨b,read,eq⟩ := Option.map_eq_some_iff.mp chosen
  have written := parseBody_exact (n+1) g e b read
  refine ⟨n,b,?_,eq⟩
  change body = LambdaTower.wrap n e at shape
  exact congrArg Expr.lam (shape.trans (congrArg (LambdaTower.wrap n) written.symm))

private theorem sound (env : Env) (body : Expr) (s : Scheme) (h : candidate env.locals body = some s) :
    (∃ t, s.Instance t) ∧ (∀ t, s.Instance t → Typing env (.lam body) t) ∧ s.bounds = [] := by
  obtain ⟨n,b,shape,rfl⟩ := candidate_exact h
  refine ⟨packet_live b,?_,rfl⟩
  intro t one
  change LocalTyping env.enums (env.locals.map Binding.signature) (.lam body) t
  rw [shape]
  exact packet_sound _ b t one

private theorem principal (env : Env) (body : Expr) (s : Scheme)
    (h : candidate env.locals body = some s) (t : MonoTy) (typed : Typing env (.lam body) t) :
    ∃ u, s.Instance u ∧ Subtype u t := by
  obtain ⟨n,b,shape,rfl⟩ := candidate_exact h
  change LocalTyping env.enums (env.locals.map Binding.signature) (.lam body) t at typed
  rw [shape] at typed
  exact packet_principal _ b t typed

end ScopedLambda


namespace ScopedLambda

mutual
  private theorem written_body {n : Nat} {g : List Signature} (b : Body n g) : parseBody n g b.expr = some b := by
    cases b
    case read j keys =>
      have exactRead : tryRead n g (access j.val keys) = some (Body.read j keys) := by
        simp [tryRead,findAccess_access,j.isLt]
      cases keys with
      | nil => simp [Body.expr,access,parseBody,openName,j.isLt]
      | cons key tail => exact exactRead
    case capture j =>
      have outside : ¬ n+j.val < n := by omega
      simp [Body.expr,parseBody,openName,outside,j.isLt]
    case literal l => rfl
    case record fs => simp [Body.expr,parseBody,written_fields fs]
  termination_by structural b

  private theorem written_fields {n : Nat} {g : List Signature} (fs : Fields n g) : parseFields n g fs.exprs = some fs := by
    cases fs
    case nil => rfl
    case cons _ b tail =>
      simp [Fields.exprs,parseFields,written_body b,written_fields tail]
  termination_by structural fs
end

private theorem peel_body {n : Nat} {g : List Signature} (b : Body n g) : peel b.expr = (0,b.expr) := by
  cases b
  case read j keys => cases keys <;> rfl
  all_goals rfl

private theorem peel_wrap_body {n : Nat} {g : List Signature} (k : Nat) (b : Body n g) :
    peel (LambdaTower.wrap k b.expr) = (k,b.expr) := by
  induction k with
  | zero => exact peel_body b
  | succ k ih => simp [LambdaTower.wrap,peel,ih]

private theorem candidate_reads_written (n : Nat) {g : List Signature} (b : Body (n+1) g) :
    candidate g (LambdaTower.wrap n b.expr) = some (pack b) := by
  rw [candidate,peel_wrap_body]
  change (parseBody (n+1) g b.expr).map pack = _
  rw [written_body]
  rfl

end ScopedLambda


private def writtenLambdaIn (env : Env) (body : Expr) : Option Scheme :=
  match writtenLambda body with
  | some packet => some packet
  | none => match LambdaCapture.candidate env body with
    | some packet => some packet
    | none => match LambdaTower.candidate body with
      | some packet => some packet
      | none => LambdaPrefix.candidate body

private theorem writtenLambdaIn_sound (env : Env) (body : Expr) (s : Scheme)
    (hit : writtenLambdaIn env body = some s) :
    (∃ t, s.Instance t) ∧ (∀ t, s.Instance t → Typing env (.lam body) t) ∧ s.bounds = [] := by
  cases selected : writtenLambda body with
  | none =>
    cases inner : LambdaCapture.candidate env body with
    | none =>
      cases tower : LambdaTower.candidate body with
      | none => exact LambdaPrefix.sound env body s (by simpa [writtenLambdaIn,selected,inner,tower] using hit)
      | some got => exact LambdaTower.sound env body s (by simpa [writtenLambdaIn,selected,inner,tower] using hit)
    | some got => exact LambdaCapture.sound env body s (by simpa [writtenLambdaIn,selected,inner] using hit)
  | some packet => exact writtenLambda_sound env body s (by simpa [writtenLambdaIn,selected] using hit)

private theorem writtenLambdaIn_principal (env : Env) (body : Expr) (s : Scheme)
    (hit : writtenLambdaIn env body = some s) (t : MonoTy) (typed : Typing env (.lam body) t) :
    ∃ u, s.Instance u ∧ Subtype u t := by
  cases selected : writtenLambda body with
  | none =>
    cases inner : LambdaCapture.candidate env body with
    | none =>
      cases tower : LambdaTower.candidate body with
      | none => exact LambdaPrefix.principal env body s (by simpa [writtenLambdaIn,selected,inner,tower] using hit) t typed
      | some got => exact LambdaTower.principal env body s (by simpa [writtenLambdaIn,selected,inner,tower] using hit) t typed
    | some got => exact LambdaCapture.principal env body s (by simpa [writtenLambdaIn,selected,inner] using hit) t typed
  | some packet => exact writtenLambda_principal env body s (by simpa [writtenLambdaIn,selected] using hit) t typed

namespace AliasTransport

mutual
/-- Semantic changes to an existing binding, stable under freshly captured contexts. -/
private inductive Mapping : Binding → Binding → Prop where
  | keep (b : Binding) : Mapping b b
  | copy {Γ Γ' : List Binding} {rhs : Expr} : ContextMap Γ Γ' →
      Mapping (.poly rhs Γ) (.poly rhs Γ')
  | toPoly {Γ : List Binding} {j : Nat} {s : Signature}
      (read : Γ[j]? = some (.signature s)) :
      Mapping (.signature s) (.poly (.var j) Γ)
  | toSignature {Γ : List Binding} {j : Nat} {s : Signature}
      (read : Γ[j]? = some (.signature s)) :
      Mapping (.poly (.var j) Γ) (.signature s)
  | releaseMono {s : Signature} {u v : MonoTy}
      (one : s.Instance u) (weak : Subtype u v) :
      Mapping (.mono v) (.signature s)

private inductive ContextMap : List Binding → List Binding → Prop where
  | nil : ContextMap [] []
  | cons {a b Γ Δ} : Mapping a b → ContextMap Γ Δ → ContextMap (a::Γ) (b::Δ)
end

private theorem same (Γ : List Binding) : ContextMap Γ Γ := by
  induction Γ with
  | nil => exact .nil
  | cons b tail ih => exact .cons (.keep b) ih

private theorem samePrefix (block : List Binding) {Γ Γ' : List Binding}
    (h : ContextMap Γ Γ') : ContextMap (block++Γ) (block++Γ') := by
  induction block with
  | nil => exact h
  | cons b tail ih => exact .cons (.keep b) ih

private theorem matched {Γ Γ' : List Binding} (rel : ContextMap Γ Γ')
    (i : Nat) (b : Binding) (look : Γ[i]? = some b) :
    ∃ b', Γ'[i]? = some b' ∧ Mapping b b' := by
  cases i with
  | zero =>
    cases rel with
    | nil => contradiction
    | cons head tail =>
      cases Option.some.inj look
      exact ⟨_,rfl,head⟩
  | succ k =>
    cases rel with
    | nil => contradiction
    | cons head tail => exact matched tail k b look
termination_by i

private def Replay (Γ : List Binding) (e : Expr) {p : Polarity} (t : Ty Empty p)
    (E : List EnumDecl) : Prop :=
  ∀ (i j : Nat) (s : Signature) (Δ : List Binding), e = .var i →
    Γ[i]? = some (.signature s) → Δ[j]? = some (.signature s) →
    LocalTyping E Δ (.var j) t

private theorem replay_variable {E : List EnumDecl} {Γ : List Binding} {e : Expr}
    {p : Polarity} {t : Ty Empty p} (typed : LocalTyping E Γ e t) : Replay Γ e t E := by
  induction typed using LocalTyping.rec
    (motive_2 := fun _ {_} _ _ => True) (motive_3 := fun _ _ _ _ => True)
    (motive_4 := fun _ _ _ _ _ => True)
  all_goals try (intros; exact True.intro)
  case var _ _ _ b _ hit bound _ =>
    intro i j sig Δ expr source target
    cases expr
    have sameBinding : b = .signature sig := Option.some.inj (hit.symm.trans source)
    subst b
    exact .var target bound
  case subsume _ _ _ _ _ below ih =>
    intro i j sig Δ eq here there
    exact .subsume (ih i j sig Δ eq here there) below
  case check _ _ _ _ _ fits ih =>
    intro i j sig Δ eq here there
    exact .check (ih i j sig Δ eq here there) fits
  all_goals intro i j sig Δ eq; contradiction

/-- A producer or demand derivation can be transported through alias
resolution, including all lets nested inside the transported body. -/
private theorem transfer {E : List EnumDecl} {Γ : List Binding} {e : Expr}
    {p : Polarity} {t : Ty Empty p} (typed : LocalTyping E Γ e t) :
    ∀ Δ, ContextMap Γ Δ → LocalTyping E Δ e t := by
  induction typed using LocalTyping.rec
    (motive_2 := fun b {_} t _ => ∀ b' Δ (i : Nat),
      Mapping b b' → Δ[i]? = some b' → LocalTyping E Δ (.var i) t)
    (motive_3 := fun Γ fs t _ => ∀ Δ, ContextMap Γ Δ → FieldsTyping E Δ fs t)
    (motive_4 := fun Γ input arms t _ => ∀ Δ, ContextMap Γ Δ → ArmsTyping E Δ input arms t)
  case var _ _ i b _ hit read ih =>
    intro Δ rel
    obtain ⟨b',there,map⟩ := matched rel i b hit
    exact ih b' Δ i map there
  case lit => intro _ _; exact .lit
  case lam _ _ _ _ valid inner ih =>
    intro Δ rel
    exact .lam valid (ih _ (.cons (.keep _) rel))
  case app _ _ _ _ _ left right hl hr =>
    intro Δ rel
    exact .app (hl Δ rel) (hr Δ rel)
  case letValue _ _ _ _ _ _ isV rhs body hr hb =>
    intro Δ rel
    exact .letValue isV (hr Δ rel) (hb _ (.cons (.copy rel) rel))
  case letMono _ _ _ _ _ _ rhs body hr hb =>
    intro Δ rel
    exact .letMono (hr Δ rel) (hb _ (.cons (.keep _) rel))
  case record _ _ _ _ ih => intro Δ rel; exact .record (ih Δ rel)
  case field _ _ _ _ _ _ ih => intro Δ rel; exact .field (ih Δ rel)
  case ctor _ _ _ _ _ _ decl tag scheme =>
    intro Δ rel
    exact .ctor decl tag scheme
  case caseE _ _ _ _ _ _ openNonempty cover _ hi ha =>
    intro Δ rel
    exact .caseE (hi Δ rel) openNonempty cover (ha Δ rel)
  case subsume _ _ _ _ _ below ih => intro Δ rel; exact .subsume (ih Δ rel) below
  case check _ _ _ _ _ fits ih => intro Δ rel; exact .check (ih Δ rel) fits
  case mono =>
    rename_i _ b' Δ i rel atVar
    cases rel with
    | keep => exact .var atVar .mono
    | releaseMono one weak => exact .subsume (.var atVar (.signature one)) weak
  case parameter =>
    rename_i _ _ _ valid obs b' Δ i rel atVar
    cases rel
    exact .var atVar (.parameter valid obs)
  case signature =>
    rename_i _ _ one b' Δ i rel atVar
    cases rel with
    | keep => exact .var atVar (.signature one)
    | toPoly read => exact .var atVar (.poly (.var read (.signature one)))
  case poly =>
    rename_i _ _ _ _ read ih b' Δ i rel atVar
    cases rel with
    | keep => exact .var atVar (.poly read)
    | copy sameCaptured => exact .var atVar (.poly (ih _ sameCaptured))
    | toSignature oldLook => exact replay_variable read _ i _ Δ rfl oldLook atVar
  all_goals first
    | exact FieldsTyping.nil
    | exact ArmsTyping.nil
    | (apply FieldsTyping.cons <;> solve_by_elim)
    | (intro Δ rel; exact ArmsTyping.nil)
    | (intro Δ rel; apply ArmsTyping.cons <;> solve_by_elim [samePrefix])

end AliasTransport

namespace AliasTransport

private def LetRead (E : List EnumDecl) (Γ : List Binding) (expr : Expr)
    {p : Polarity} (t : Ty Empty p) : Prop :=
  ∀ i body sig, expr = .letE (.var i) body → Γ[i]? = some (.signature sig) →
    LocalTyping E (.signature sig :: Γ) body t

private theorem let_body_forward {E : List EnumDecl} {Γ : List Binding} {expr : Expr}
    {p : Polarity} {t : Ty Empty p} (typed : LocalTyping E Γ expr t) :
    LetRead E Γ expr t := by
  induction typed using LocalTyping.rec
    (motive_2 := fun _ {_} _ _ => True) (motive_3 := fun _ _ _ _ => True)
    (motive_4 := fun _ _ _ _ _ => True)
  all_goals try (intros; exact True.intro)
  case letValue _ Γ _ _ _ _ _ _ body _ _ =>
    intro i e sig form lookup
    cases form
    exact transfer body _ (.cons (.toSignature lookup) (same Γ))
  case letMono _ Γ _ _ _ _ rhs body _ _ =>
    intro i e sig form lookup
    cases form
    obtain ⟨v,inst,below⟩ := LambdaCapture.sig_read_base rhs i sig rfl lookup
    exact transfer body _ (.cons (.releaseMono inst below) (same Γ))
  case subsume _ _ _ _ _ below ih =>
    intro i body sig eq read
    exact .subsume (ih i body sig eq read) below
  case check _ _ _ _ _ fit ih =>
    intro i body sig eq read
    exact .check (ih i body sig eq read) fit
  all_goals intro i body sig same; contradiction

private theorem let_body_back {E : List EnumDecl} {Γ : List Binding} {i : Nat}
    {sig : Signature} {body : Expr} {p : Polarity} {t : Ty Empty p}
    (lookup : Γ[i]? = some (.signature sig))
    (typed : LocalTyping E (.signature sig :: Γ) body t) :
    LocalTyping E Γ (.letE (.var i) body) t := by
  obtain ⟨u,read⟩ := signature_inhabited sig
  have typedRhs : LocalTyping E Γ (.var i) u := .var lookup (.signature read)
  exact .letValue rfl typedRhs (transfer typed _ (.cons (.toPoly lookup) (same Γ)))

private def withAlias (env : Env) : Expr → Option Env
  | .var i => (env.locals[i]?).map fun s => ⟨s::env.locals,env.enums⟩
  | _ => none

private theorem withAlias_exact {env Δ : Env} {rhs : Expr}
    (h : withAlias env rhs = some Δ) :
    ∃ i s, rhs = .var i ∧ env.locals[i]? = some s ∧ Δ = ⟨s::env.locals,env.enums⟩ := by
  cases rhs <;> try contradiction
  case var i =>
    obtain ⟨s,seen,result⟩ := Option.map_eq_some_iff.mp h
    exact ⟨i,s,rfl,seen,result.symm⟩

private theorem withAlias_typing {env Δ : Env} {rhs body : Expr}
    (read : withAlias env rhs = some Δ) (t : MonoTy) :
    Typing env (.letE rhs body) t ↔ Typing Δ body t := by
  obtain ⟨i,s,rfl,hit,rfl⟩ := withAlias_exact read
  have seen : (env.locals.map Binding.signature)[i]? = some (.signature s) := by
    rw [List.getElem?_map,hit]
    rfl
  exact ⟨fun typed => let_body_forward typed i body s rfl seen, let_body_back seen⟩

end AliasTransport

namespace AliasTransport

private def FoundValid (key : Nat) {p : Polarity} (x : Ty Empty p) : Prop :=
  match p with
  | .demand => True
  | .producer => x.Valid → ∀ found, LambdaReads.projected key x = some found → found.Valid

private theorem found_valid (key : Nat) {p : Polarity} (s : Ty Empty p) :
    FoundValid key s := by
  induction s using Ty.rec (motive_2 := fun _ _ => True) (motive_3 := fun _ _ => True)
  all_goals try exact True.intro
  case union a b ha hb =>
    intro valid found hit
    change LambdaReads.meetFieldSupply (LambdaReads.projected key a) (LambdaReads.projected key b) =
      some found at hit
    cases al : LambdaReads.projected key a <;> cases bl : LambdaReads.projected key b <;>
      simp only [al,bl,LambdaReads.meetFieldSupply] at hit
    all_goals try contradiction
    cases Option.some.inj hit
    exact ⟨ha valid.1 _ al,hb valid.2 _ bl⟩
  case record =>
    rename_i p fs _
    cases p
    · intro valid b hit
      exact PrimitiveCase.closedField_valid fs key b valid hit
    · trivial
  case never =>
    rename_i p
    cases p
    · intro _ b hit
      change some (.never : MonoTy) = some b at hit
      cases Option.some.inj hit
      trivial
    · trivial
  case arrow mode _ _ _ _ =>
    cases mode
    · intro _ out impossible
      change none = some out at impossible
      contradiction
    · trivial
  case tycon mode _ _ _ =>
    cases mode
    · intro _ out impossible
      change none = some out at impossible
      contradiction
    · trivial
  case param => rename_i _ empty; exact Empty.elim empty
  all_goals (rename_i mode; cases mode <;> first | trivial | (intro _ _ h; contradiction))

private theorem lift_read (key : Nat) (s b : MonoTy) (sv : s.Valid) (bv : b.Valid)
    (hit : LambdaReads.projected key s = some b) : Subtype s (.record (.cons key b .nil)) := by
  refine ⟨sv,⟨bv,trivial⟩,?_⟩
  intro c d accepted
  refine ⟨sv,accepted.2.1,?_⟩
  intro k q query
  have seen := accepted.2.2 k q query
  cases q
  case field label payload =>
    rw [fieldAtCons] at seen
    by_cases same : key = label
    · subst label
      rw [ite_eq_left rfl] at seen
      exact (LambdaReads.projected_observes key s c k payload).mpr
        (by simpa only [hit,LambdaReads.fieldObserves] using seen)
    · rw [ite_eq_right same] at seen
      cases k <;> contradiction
  case records =>
    have read : Probe.holdsAt c k s (.field key .trivial) :=
      (LambdaReads.projected_observes key s c k .trivial).mpr
        (by simpa only [hit,LambdaReads.fieldObserves] using Ground.trivial_probe c k b)
    exact LambdaReads.field_implies_record s read
  all_goals first | exact Ground.trivial_probe .. | cases k <;> contradiction

private theorem recover_field (key : Nat) (s : MonoTy) (d : Demand)
    (need : Accepts CastTable.empty s (.record (.cons key d .nil))) :
    ∃ b, Subtype s (.record (.cons key b .nil)) ∧ Accepts CastTable.empty b d := by
  have first : Probe.holdsAt CastTable.empty 0 s (.field key .trivial) :=
    need.2.2 0 (.field key .trivial)
      ((one_field_read _ _ _ _ _).mpr (Ground.trivial_probe ..))
  have test := (LambdaReads.projected_observes key s CastTable.empty 0 .trivial).mp first
  cases hit : LambdaReads.projected key s with
  | none => simp only [hit,LambdaReads.fieldObserves] at test
  | some b =>
    have bv := found_valid key s need.1 b hit
    refine ⟨b,lift_read key s b need.1 bv hit,⟨bv,need.2.1.1,?_⟩⟩
    intro k q demand
    have read := need.2.2 k (.field key q) ((one_field_read _ _ _ _ _).mpr demand)
    have result := (LambdaReads.projected_observes key s CastTable.empty k q).mp read
    simpa only [LambdaReads.fieldObserves,hit] using result

end AliasTransport

namespace AliasTransport

/-- Environments built only from signatures, shared values and captured
value lets cannot supply a demand directly via a parameter observation.
The captured context must satisfy the same discipline. -/
private inductive NoParam : Binding → Prop where
  | sig (s : Signature) : NoParam (.signature s)
  | mono (v : MonoTy) : NoParam (.mono v)
  | poly (rhs : Expr) (ctx : List Binding) (safe : ∀ b ∈ ctx, NoParam b) :
      NoParam (.poly rhs ctx)

private abbrev ContextReady (Γ : List Binding) : Prop := ∀ b ∈ Γ, NoParam b

private def Recheck (E : List EnumDecl) (Γ : List Binding) (expr : Expr)
    {p : Polarity} (t : Ty Empty p) : Prop :=
  match p with
  | .producer => True
  | .demand => ContextReady Γ →
    ∃ v, LocalTyping E Γ expr v ∧ Accepts CastTable.empty v t

private def RecheckBinding (E : List EnumDecl) (b : Binding)
    {p : Polarity} (t : Ty Empty p) : Prop :=
  match p with
  | .producer => True
  | .demand => NoParam b →
    ∃ v, BindingTyping E b v ∧ Accepts CastTable.empty v t

private theorem context_next {Γ : List Binding} {b : Binding} (cb : NoParam b)
    (ready : ContextReady Γ) : ContextReady (b::Γ) := by
  intro v mem
  rcases List.mem_cons.mp mem with rfl | later
  · exact cb
  · exact ready v later

private theorem to_producer {E : List EnumDecl} {Γ : List Binding} {e : Expr}
    {p : Polarity} {t : Ty Empty p} (typed : LocalTyping E Γ e t) : Recheck E Γ e t := by
  induction typed using LocalTyping.rec
    (motive_2 := fun b {_} t _ => RecheckBinding E b t)
    (motive_3 := fun _ _ _ _ => True)
    (motive_4 := fun _ _ _ _ _ => True)
  all_goals try exact True.intro
  case var mode ctx i b _ found read ih =>
    cases mode
    · trivial
    · intro ready
      obtain ⟨v,again,fit⟩ := ih (ready b (List.mem_of_getElem? found))
      exact ⟨v,.var found again,fit⟩
  case letValue mode Γ rhs _ body out isVal rhsTyping bodyTyping hr hb =>
    cases mode
    · trivial
    · intro ready
      obtain ⟨t,b,fit⟩ := hb (context_next (.poly rhs Γ ready) ready)
      exact ⟨t,.letValue isVal rhsTyping b,fit⟩
  case letMono mode Γ rhs t body out rhsTyping bodyTyping hr hb =>
    cases mode
    · trivial
    · intro ready
      obtain ⟨v,b,fit⟩ := hb (context_next (.mono t) ready)
      exact ⟨v,.letMono rhsTyping b,fit⟩
  case field mode Γ source key d typed ih =>
    cases mode
    · trivial
    · intro ready
      obtain ⟨v,producer,fit⟩ := ih ready
      obtain ⟨b,sub,check⟩ := recover_field key v d fit
      exact ⟨b,.field (.subsume producer sub),check⟩
  case check _ _ source _ prior fits _ => exact fun _ => ⟨source,prior,fits⟩
  case parameter mode _ _ valid seen =>
    cases mode
    · trivial
    · intro ready
      cases ready
  case poly mode ctx rhs _ read ih =>
    cases mode
    · trivial
    · intro ready
      cases ready with
      | poly _ _ nested =>
        obtain ⟨v,typed,fit⟩ := ih nested
        exact ⟨v,.poly typed,fit⟩
  all_goals (intros; exact True.intro)

private theorem infer_env_check {env : Env} {e : Expr} {d : Demand}
    (typed : LocalTyping env.enums (env.locals.map Binding.signature) e d) :
    ∃ v, Typing env e v ∧ Accepts CastTable.empty v d := by
  apply to_producer typed
  intro b mem
  obtain ⟨s,_,same⟩ := List.mem_map.mp mem
  subst b
  exact .sig s

end AliasTransport

/-- Keep the published result when a prior route already recognizes it.
The general read compiler handles the whole remaining written-value
scope, not individual missing examples. -/
private def scopedWrittenLambdaIn (env : Env) (body : Expr) : Option Scheme :=
  match writtenLambdaIn env body with
  | some s => some s
  | none => ScopedLambda.candidate env.locals body

private theorem scopedWrittenLambdaIn_sound (env : Env) (body : Expr) (s : Scheme)
    (h : scopedWrittenLambdaIn env body = some s) :
    (∃ t, s.Instance t) ∧ (∀ t, s.Instance t → Typing env (.lam body) t) ∧ s.bounds = [] := by
  cases former : writtenLambdaIn env body with
  | none => exact ScopedLambda.sound env body s (by simpa [scopedWrittenLambdaIn,former] using h)
  | some prior =>
    have eq : prior = s := by simpa [scopedWrittenLambdaIn,former] using h
    subst s
    exact writtenLambdaIn_sound env body prior former

private theorem scopedWrittenLambdaIn_principal (env : Env) (body : Expr) (s : Scheme)
    (h : scopedWrittenLambdaIn env body = some s) (t : MonoTy)
    (typed : Typing env (.lam body) t) : ∃ u, s.Instance u ∧ Subtype u t := by
  cases former : writtenLambdaIn env body with
  | none => exact ScopedLambda.principal env body s (by simpa [scopedWrittenLambdaIn,former] using h) t typed
  | some prior =>
    have eq : prior = s := by simpa [scopedWrittenLambdaIn,former] using h
    subst s
    exact writtenLambdaIn_principal env body prior former t typed

mutual
  /-- The public step keeps original packet rows. Each accepted case arm is
  checked separately with the selected constructor's monomorphic payloads. -/
  def infer (env : Env) : Expr → Except InferError Scheme
    | .app fn arg =>
      match infer env fn with
      | .error why => .error why
      | .ok f =>
        match infer env arg with
        | .error why => .error why
        | .ok a =>
          if rawNever f then .ok bottomScheme else
          match Application.emitForCall f a with
          | none => .error .untypable
          | some s => if checkCallPacket s then .ok s else .error .untypable
    | .caseE source arms =>
      match infer env source with
      | .error why => .error why
      | .ok chosen =>
        match symbolicCase env chosen arms with
        | some result => result
        | none =>
          let head := chooseCasePlan chosen arms
          if casePlanCovered env head arms then inferArms env head arms else .error .untypable
    | .letE rhs body =>
      match AliasTransport.withAlias env rhs with
      | none => .error .untypable
      | some opened => infer opened body
    | .lam body => match scopedWrittenLambdaIn env body with
      | some packet => .ok packet
      | none => .error .untypable
    | other => inferAtom env other
  termination_by structural e => e

  private def inferArms (env : Env) (head : CasePlan) : List (Pattern × Expr) → Except InferError Scheme
    | [] => .error .untypable
    | (pattern,body) :: more =>
      match planPayload env head pattern with
      | none => .error .untypable
      | some fields =>
        match infer (payloadEnv env fields) body with
        | .error why => .error why
        | .ok primary =>
          match more with
          | [] => .ok primary
          | _ :: _ =>
            match inferArms env head more with
            | .error why => .error why
            | .ok suffix => .ok (DeferredCase.packet primary suffix)
  termination_by structural arms => arms
end

private def demandRow {n : Nat} : Bound (Fin n) → Prop
  | .accepts _ _ => True
  | _ => False

private def DemandRows {n : Nat} (rows : List (Bound (Fin n))) : Prop :=
  ∀ row ∈ rows, demandRow row

private theorem atom_rows_empty (env : Env) (e : Expr) (s : Scheme)
    (h : inferAtom env e = .ok s) : s.bounds = [] := by
  cases e <;> try (simp [inferAtom] at h)
  case var j =>
    cases a : env.locals[j]? with
    | none => simp [a] at h
    | some sig =>
      have eq : signatureScheme sig = s := by simpa [a] using h
      subst s
      rfl
  case lit value =>
    have eq : literalScheme value = s := by simpa [inferAtom] using h
    subst s
    rfl
  case ctor f t =>
    cases a : env.enums[f]? with
    | none => simp [a] at h
    | some decl =>
      cases b : decl.constructors[t]? with
      | none => simp [a,b] at h
      | some args =>
        have eq : signatureScheme (decl.signature f args) = s := by simpa [a,b] using h
        subst s
        rfl

private theorem normalize_demands {n : Nat} (rows : List (Bound (Fin n)))
    (all : DemandRows rows) : Centers.normalizeRows rows = rows := by
  induction rows with
  | nil => rfl
  | cons front tail ih =>
    have h := all front (List.Mem.head _)
    have next := ih (fun r mem => all r (List.Mem.tail _ mem))
    cases front with
    | subtype | within => contradiction
    | accepts a b =>
      change Bound.accepts a b :: Centers.normalizeRows tail = Bound.accepts a b :: tail
      rw [next]

private theorem mapped_demand {n m : Nat} (fix : Fin n → Fin m) (r : Bound (Fin n))
    (h : demandRow r) : demandRow (Application.mapBound fix r) := by
  cases r with
  | subtype | within => contradiction
  | accepts => exact True.intro

private theorem application_rows (f a s : Scheme) (hf : DemandRows f.bounds)
    (ha : DemandRows a.bounds) (hit : Application.emit f a = some s) :
    DemandRows s.bounds := by
  unfold Application.emit at hit
  split at hit
  · rename_i dom out _
    cases hit
    have combined : DemandRows (Application.packet f a dom out).bounds := by
      intro b mem
      rcases List.mem_cons.mp mem with rfl | tail
      · exact True.intro
      · rcases List.mem_append.mp tail with left | right
        · obtain ⟨orig,fromLeft,rfl⟩ := List.mem_map.mp left
          exact mapped_demand _ orig (hf orig fromLeft)
        · obtain ⟨orig,fromRight,rfl⟩ := List.mem_map.mp right
          exact mapped_demand _ orig (ha orig fromRight)
    change DemandRows (Centers.normalizeRows (Application.packet f a dom out).bounds)
    simpa only [normalize_demands _ combined] using combined
  · contradiction

private theorem application_dispatch_rows (f a s : Scheme) (hf : DemandRows f.bounds)
    (ha : DemandRows a.bounds) (hit : Application.emitForCall f a = some s) :
    DemandRows s.bounds := by
  obtain ⟨virtual,chosen,emitted⟩ := Option.bind_eq_some_iff.mp hit
  obtain ⟨d,r,_,rfl⟩ := Application.fromView_description f virtual chosen
  exact application_rows ⟨f.parameters,f.bounds,.arrow d r⟩ a s hf ha emitted

private theorem application_parameters (f a s : Scheme) (hit : Application.emit f a = some s) :
    s.parameters = f.parameters + a.parameters := by
  unfold Application.emit at hit
  split at hit
  · cases hit
    rfl
  · contradiction

private def SafeReturn (env : Env) (e : Expr) : Prop :=
  ∀ s, infer env e = .ok s →
    ((∃ t, s.Instance t) ∧ ∀ t, s.Instance t → Typing env e t) ∧
      DemandRows s.bounds

private theorem atom_safe_return (env : Env) (e : Expr)
    (old : infer env e = inferAtom env e) : SafeReturn env e := by
  intro s hit
  rw [old] at hit
  have only := atom_rows_empty env e s hit
  exact ⟨inferAtom_sound env e s hit,(fun _ mem => by rw [only] at mem; cases mem)⟩

private def SafeArmReturn (env : Env) (arms : List (Pattern × Expr)) : Prop :=
  ∀ head s, inferArms env head arms = .ok s →
    arms ≠ [] ∧ (∃ t, s.Instance t) ∧
      (∀ input, SoundCaseInput head input → ∀ t, s.Instance t →
        ArmsTyping env.enums (env.locals.map Binding.signature) input arms t) ∧
      DemandRows s.bounds

private theorem branch_rows (l r : Scheme) (left : DemandRows l.bounds) (right : DemandRows r.bounds) :
    DemandRows (DeferredCase.packet l r).bounds := by
  intro b mem
  rcases List.mem_append.mp mem with inL | inR
  · obtain ⟨row,origin,rfl⟩ := List.mem_map.mp inL
    exact mapped_demand _ row (left row origin)
  · obtain ⟨row,origin,rfl⟩ := List.mem_map.mp inR
    exact mapped_demand _ row (right row origin)

private theorem single_nominal_arm {env : Env} {input t : MonoTy} {e : Expr}
    (head : Option Nat) (p : Pattern) (fields : List (AnnotationTy (Fin 0)))
    (agrees : HeadAgrees head input)
    (yes : armPayload env head p = some fields) (typed : Typing (payloadEnv env fields) e t) :
    ArmsTyping env.enums (env.locals.map Binding.signature) input [(p,e)] t := by
  let locals := fields.map payloadType
  have localTyped : LocalTyping env.enums (locals.map Binding.mono ++ env.locals.map Binding.signature) e t := by
    simpa only [locals,List.map_map,Function.comp_def] using (typing_with_fixed_payloads env fields e t).mp typed
  refine .cons (locals := locals) ?_ localTyped .nil
  cases p
  case wildcard =>
    have empty : fields = [] := Option.some.inj yes |>.symm
    change locals = []
    simp [locals,empty]
  case bind => contradiction
  case ctor family tag arity =>
    obtain ⟨atHead,ctors,de,ar,len⟩ := selected_payloads env head family tag arity fields yes
    rw [agrees family atHead]
    let x : Assignment 0 := Ground.anyAssignment 0
    refine ⟨_,de,fields,ar,len,x,Ground.any_coherent 0,?_,rfl,?_⟩
    · refine ⟨trivial,rfl,?_⟩
      change TyArgs.Exposes .nil .nil
      simp [TyArgs.Exposes]
    · intro ty member
      obtain ⟨a,_,rfl⟩ := List.mem_map.mp member
      exact (Ground.closed_annotation_mirrored a).1

private theorem pointSpine_exposes (as : List ClosedCaseTy) :
    (pointSpine .producer as).Exposes (pointSpine .producer as) := by
  induction as with
  | nil => simp [pointSpine,TyArgs.Exposes]
  | cons a rest ih => simp [pointSpine,TyArgs.Exposes,ih]

private theorem single_allowed_arm {env : Env} {input t : MonoTy} {e : Expr}
    (plan : CasePlan) (p : Pattern) (fields : List (AnnotationTy (Fin 0)))
    (agrees : SoundCaseInput plan input)
    (yes : planPayload env plan p = some fields) (typed : Typing (payloadEnv env fields) e t) :
    ArmsTyping env.enums (env.locals.map Binding.signature) input [(p,e)] t := by
  cases plan with
  | ordinary head => exact single_nominal_arm head p fields agrees yes typed
  | invariant known =>
    let locals := fields.map payloadType
    have localTyped : LocalTyping env.enums (locals.map Binding.mono ++ env.locals.map Binding.signature) e t := by
      simpa only [locals,List.map_map,Function.comp_def] using (typing_with_fixed_payloads env fields e t).mp typed
    refine .cons (locals := locals) ?_ localTyped .nil
    cases p with
    | wildcard =>
      have empty : fields = [] := Option.some.inj yes |>.symm
      change locals = []
      simp [locals,empty]
    | bind => contradiction
    | ctor f tag arity =>
      obtain ⟨sameFamily,decl,de,same,templates,look,len,out⟩ :=
        rigidFields_declaration env known f tag arity fields yes
      let assign := known.assign decl same
      refine ⟨decl,de,templates,look,len,assign,DeferredCase.atAnnotation_coherent _,?_,?_,?_⟩
      · change input = known.producer at agrees
        rw [agrees]
        have resultOK := (annotation_mirrored assign (DeferredCase.atAnnotation_mirrored _) (decl.result f)).1
        change (((decl.result f).toTy .producer).subst assign).Valid at resultOK
        subst f
        rw [rigid_result known decl same] at resultOK ⊢
        exact ⟨resultOK,rfl,pointSpine_exposes _⟩
      · unfold locals
        rw [out]
        exact rigid_payload_list known decl same templates
      · intro ty member
        change ty ∈ fields.map payloadType at member
        obtain ⟨a,_,rfl⟩ := List.mem_map.mp member
        exact (Ground.closed_annotation_mirrored a).1

private theorem arm_safe_cons (env : Env) (front : Pattern × Expr) (last : List (Pattern × Expr))
    (hd : ∀ env', SafeReturn env' front.2) (tl : SafeArmReturn env last) :
    SafeArmReturn env (front :: last) := by
  intro head s got
  obtain ⟨p,e⟩ := front
  cases payload : planPayload env head p with
  | none => simp [inferArms,payload] at got
  | some fields =>
    cases eh : infer (payloadEnv env fields) e with
    | error _ => simp [inferArms,payload,eh] at got
    | ok first =>
      obtain ⟨⟨live,types⟩,rows⟩ := hd _ first eh
      cases last with
      | nil =>
        have eq : first = s := by simpa [inferArms,payload,eh] using got
        subst s
        exact ⟨by simp,live,(fun _ shape t h => single_allowed_arm head p fields shape payload (types t h)),rows⟩
      | cons next more =>
        rw [inferArms,payload] at got
        simp only [eh] at got
        cases rh : inferArms env head (next :: more) with
        | error _ => rw [rh] at got; contradiction
        | ok rest =>
          rw [rh] at got
          have eq : DeferredCase.packet first rest = s := Except.ok.inj got
          subst s
          obtain ⟨_,liveR,typesR,rowsR⟩ := tl head rest rh
          obtain ⟨u,hu⟩ := live
          obtain ⟨v,hv⟩ := liveR
          refine ⟨by simp,⟨.union u v,(DeferredCase.packet_instance_iff _ _ _).mpr ⟨u,v,hu,hv,rfl⟩⟩,
            ?_,branch_rows first rest rows rowsR⟩
          intro input shape t inst
          exact DeferredCase.packet_arms_sound first rest
            (fun u h => single_allowed_arm head p fields shape payload (types u h)) (typesR input shape) t inst

private theorem ScopedCode.demands {n : Nat} {locals : List (Ty (Fin n) .producer)}
    {e : Expr} {ty : Ty (Fin n) .producer} (code : ScopedCode locals e ty) : DemandRows code.rows := by
  induction code with
  | read _ | lit _ => exact fun _ mem => False.elim (List.not_mem_nil mem)
  | call f a ihF ihA =>
    intro row mem
    rcases List.mem_cons.mp mem with rfl | old
    · exact True.intro
    · exact (List.mem_append.mp old).elim (ihF row) (ihA row)
  | field src found ih => exact ih

private theorem SymbolicArms.demands {env : Env} {s : Scheme} {sc : SymbolicScope env s}
    {arms : List (Pattern × Expr)} (br : SymbolicArms sc arms) : DemandRows br.rows := by
  induction br with
  | nil => intro _ mem; exact False.elim (List.not_mem_nil mem)
  | cons hd _ ih =>
    intro row mem
    exact (List.mem_append.mp mem).elim (hd.program.proof.demands row) (ih row)

private theorem case_safe (env : Env) (source : Expr) (arms : List (Pattern × Expr))
    (ss : SafeReturn env source) (sa : SafeArmReturn env arms) :
    SafeReturn env (.caseE source arms) := by
  intro s got
  cases wh : infer env source with
  | error _ => simp [infer,wh] at got
  | ok primary =>
    cases symbolic : symbolicCase env primary arms with
    | some verdict =>
      cases verdict with
      | error why => simp [infer,wh,symbolic] at got
      | ok packet =>
        have same : packet = s := by simpa [infer,wh,symbolic] using got
        subst s
        obtain ⟨pr,eq,live⟩ := symbolicCase_readback symbolic
        subst packet
        obtain ⟨⟨sourceLive,sourceOK⟩,isDemand⟩ := ss primary wh
        have ready : ∃ t, pr.packet.Instance t := by
          rcases live with inherited | checked
          · obtain ⟨input,⟨valid,x,coh,rows,returned⟩⟩ := sourceLive
            have w : SourceWitness primary x :=
              ⟨coh,(fun r mem => by cases r <;> exact rows _ mem),returned.symm ▸ valid⟩
            exact ⟨_,pr.emits_instance x w (fun r mem => pr.scope.head.inherited_holds x w.1 w.2.1 w.2.2 r
              (List.all_eq_true.mp inherited r mem))⟩
          · exact checked
        refine ⟨⟨ready,?_⟩,?_⟩
        · intro t inst
          obtain ⟨z,zReady,extra,parts⟩ := pr.reads_instance inst
          rw [← parts]
          exact pr.sound source z zReady extra (sourceOK _ (source_instance_of_witness primary z zReady))
        · intro b mem
          change b ∈ pr.scope.head.keep :: (primary.bounds ++ pr.branches.rows) at mem
          rcases List.mem_cons.mp mem with rfl | prior
          · exact True.intro
          · exact (List.mem_append.mp prior).elim (isDemand b) (pr.branches.demands b)
    | none =>
      let head := chooseCasePlan primary arms
      by_cases cover : casePlanCovered env (chooseCasePlan primary arms) arms = true
      · have armsOK : inferArms env head arms = .ok s := by simpa [infer,wh,symbolic,cover] using got
        obtain ⟨nonempty,live,typed,rows⟩ := sa head s armsOK
        obtain ⟨⟨⟨input,inst⟩,sourceOK⟩,_⟩ := ss primary wh
        obtain ⟨view,below,agrees⟩ := choose_plan_input inst arms
        exact ⟨⟨live,fun _ h => case_from_coverage (.subsume (sourceOK input inst) below)
          agrees nonempty cover (typed view agrees _ h)⟩,rows⟩
      · simp [infer,wh,symbolic,cover] at got

private theorem safe_return (env : Env) (e : Expr) : SafeReturn env e := by
  suffices ∀ Δ, SafeReturn Δ e from this env
  apply Expr.rec
    (motive_1 := fun x => ∀ Δ, SafeReturn Δ x)
    (motive_2 := fun _ => True) (motive_3 := fun as => ∀ Δ, SafeArmReturn Δ as)
    (motive_4 := fun _ => True) (motive_5 := fun a => ∀ Δ, SafeReturn Δ a.2)
    (t := e)
  all_goals try (intros; exact True.intro)
  all_goals try (intros; apply atom_safe_return; rfl)
  case lam =>
    intro body _ Δ s result
    cases h : scopedWrittenLambdaIn Δ body with
    | none => simp [infer,h] at result
    | some packet =>
      have eq : packet = s := by simpa [infer,h] using result
      subst s
      obtain ⟨live,valid,rows⟩ := scopedWrittenLambdaIn_sound Δ body packet h
      refine ⟨⟨live,valid⟩,?_⟩
      rw [rows]
      intro _ nope
      cases nope
  case letE =>
    intro rhs body _ ih Δ s result
    cases selected : AliasTransport.withAlias Δ rhs with
    | none => simp [infer,selected] at result
    | some opened =>
      have got : infer opened body = .ok s := by simpa [infer,selected] using result
      obtain ⟨⟨live,typed⟩,rows⟩ := ih opened s got
      exact ⟨⟨live,fun t one => (AliasTransport.withAlias_typing selected t).mpr (typed t one)⟩,rows⟩
  case caseE =>
    intro e arms ihE ihArms Δ
    exact case_safe Δ e arms (ihE Δ) (ihArms Δ)
  case app =>
    intro fn arg ihf iha Δ s result
    cases f : infer Δ fn with
    | error _ => simp [infer,f] at result
    | ok fScheme =>
      cases a : infer Δ arg with
      | error _ => simp [infer,f,a] at result
      | ok aScheme =>
        cases bot : rawNever fScheme with
        | true =>
          have same : bottomScheme = s := by simpa [infer,f,a,bot] using result
          subst s
          have lf := (ihf Δ fScheme f).1
          have ra := (iha Δ aScheme a).1
          obtain ⟨u,fu⟩ := lf.1
          obtain ⟨v,av⟩ := ra.1
          have eq := raw_never_instance fScheme bot u fu
          subst u
          refine ⟨⟨⟨_,bot_instance⟩,?_⟩,?_⟩
          · intro t haveInstance
            rw [bot_only t haveInstance]
            exact bottom_application_typing Δ fn arg (lf.2 _ fu) v av.1 (ra.2 _ av)
          · exact fun _ mem => by cases mem
        | false =>
          cases candidate : Application.emitForCall fScheme aScheme with
          | none => simp [infer,f,a,bot,candidate] at result
          | some packet =>
            cases checked : checkCallPacket packet with
            | false => simp [infer,f,a,bot,candidate,checked] at result
            | true =>
              have same : packet = s := by simpa [infer,f,a,bot,candidate,checked] using result
              subst s
              have lf := ihf Δ fScheme f
              have ra := iha Δ aScheme a
              exact ⟨⟨checkCallPacket_live packet checked,
                Application.emitForCall_sound Δ fn arg fScheme aScheme packet candidate lf.1.2 ra.1.2⟩,
                application_dispatch_rows fScheme aScheme packet lf.2 ra.2 candidate⟩

  all_goals first
    | (intro _ _ s got; simp [inferArms] at got)
    | (intro head tail prior other Δ; exact arm_safe_cons Δ head tail prior (other Δ))
    | (intro p e ih; exact ih)

theorem infer_sound : Sound infer :=
  fun env e s h => (safe_return env e s h).1

theorem infer_atomic_same (env : Env) (e : Expr) (isAtom : Atomic e) :
    infer env e = inferAtom env e := by
  cases e <;> first | rfl | cases isAtom

theorem infer_atomic_principal (env : Env) (e : Expr) (target : MonoTy)
    (atom : Atomic e) (typed : Typing env e target) :
    ∃ scheme inst, infer env e = .ok scheme ∧ scheme.Instance inst ∧ Subtype inst target := by
  rw [infer_atomic_same env e atom]
  exact inferAtom_principal env e target atom typed

theorem infer_atomic_complete (env : Env) (e : Expr) (target : MonoTy)
    (atom : Atomic e) (typed : Typing env e target) :
    ∃ scheme, infer env e = .ok scheme := by
  obtain ⟨s,_,go,_,_⟩ := infer_atomic_principal env e target atom typed
  exact ⟨s,go⟩

/-- Exact application acceptance on the actual ground candidate,
conditional on the two actual child returns and an arrow packet.
This is not full declarative completeness for open applications. -/
theorem infer_ground_application_iff (env : Env) (fn arg : Expr) (f a s : Scheme)
    (outF : infer env fn = .ok f) (outA : infer env arg = .ok a)
    (fClosed : f.parameters = 0) (aClosed : a.parameters = 0)
    (emitted : Application.emit f a = some s) :
    infer env (.app fn arg) = .ok s ↔
      ∃ input : Demand, ∃ value result : MonoTy,
        f.Instance (.arrow input result) ∧ a.Instance value ∧ Accepts CastTable.empty value input := by
  have sClosed : s.parameters = 0 := by
    simp [application_parameters f a s emitted,fClosed,aClosed]
  have demand := application_rows f a s (safe_return env fn f outF).2
    (safe_return env arg a outA).2 emitted
  have canCheck : ∀ r ∈ s.bounds, Ground.supported r := by
    intro r mem
    have kind := demand r mem
    cases r with
    | subtype | within => contradiction
    | accepts => exact True.intro
  have observed : infer env (.app fn arg) = .ok s ↔ checkCallPacket s = true := by
    cases flag : checkCallPacket s <;> simp [infer,outF,outA,Application.emitForCall_of_emit f a s emitted,flag,emit_not_never f a s emitted]
  rw [observed,checkCallPacket_ground s sClosed canCheck]
  constructor
  · rintro ⟨t,inst⟩
    obtain ⟨input,value,hf,ha,compatible⟩ := (Application.emit_instance_iff f a s emitted t).mp inst
    exact ⟨input,value,t,hf,ha,compatible⟩
  · rintro ⟨input,value,t,hf,ha,compatible⟩
    exact ⟨t,(Application.emit_instance_iff f a s emitted t).mpr ⟨input,value,hf,ha,compatible⟩⟩

#print axioms infer
#print axioms infer_sound
#print axioms infer_atomic_same
#print axioms infer_atomic_principal
#print axioms infer_atomic_complete
#print axioms infer_ground_application_iff



private theorem arrow_domain_transfer {a d : Demand} {b r v : MonoTy}
    (sub : Subtype (.arrow a b) (.arrow d r))
    (fit : Accepts CastTable.empty v d) : Accepts CastTable.empty v a := by
  have acceptTarget : Accepts CastTable.empty (.arrow d r) (.arrow v .any) :=
    ⟨sub.2.1,⟨fit.1,trivial⟩,
     Ground.arrow_backward d r v .any fit.2.2
       (fun table => Ground.type_any table r) CastTable.empty⟩
  have acceptSource := sub.2.2 CastTable.empty (.arrow v .any) acceptTarget
  exact ⟨fit.1,sub.1.1,(Ground.arrow_forward a b v .any acceptSource.2.2).1⟩

/-- Subsumption of callable producer types subsumes their results, not
just the results observed in the empty table. The never argument
supplies every input observation without needing a choice of witness. -/
private theorem arrow_result_transfer {a d : Demand} {b r : MonoTy}
    (sub : Subtype (.arrow a b) (.arrow d r)) : Subtype b r := by
  refine ⟨sub.1.2,sub.2.1.2,?_⟩
  intro table q fit
  have target : Accepts table (.arrow d r) (.arrow .never q) := by
    refine ⟨sub.2.1,⟨trivial,fit.2.1⟩,?_⟩
    intro depth test ask
    cases test <;> try (cases depth <;> exact ask)
    case call v out =>
      cases depth with
      | zero => exact ⟨trivial,fit.2.2 0 out ask.2⟩
      | succ depth =>
        refine ⟨?_,fit.2.2 (depth+1) out ask.2⟩
        intro need passed
        have top := Ground.type_never CastTable.empty d depth need passed
        exact Casts.observes_mono CastTable.empty table (fun _ _ h => False.elim h)
          depth v need (ask.1 need top)
  have source := sub.2.2 table (.arrow .never q) target
  refine ⟨sub.1.2,fit.2.1,?_⟩
  intro depth out asked
  cases depth with
  | zero => exact (source.2.2 0 (.call .never out) ⟨trivial,asked⟩).2
  | succ depth =>
    exact (source.2.2 (depth+1) (.call .never out) ⟨fun _ h => h,asked⟩).2

namespace Application

private def CallablePrincipal : {p : Polarity} → Ty Empty p → Prop
  | .demand, _ => True
  | .producer, source => ∀ d r, callableView source = some (d,r) →
    ∀ input output value, Subtype source (.arrow input output) →
      Accepts CastTable.empty value input →
        Accepts CastTable.empty value d ∧ Subtype r output

private theorem callable_principal {p : Polarity} (t : Ty Empty p) : CallablePrincipal t := by
  apply Ty.rec
    (motive_1 := fun _ t => CallablePrincipal t)
    (motive_2 := fun _ _ => True) (motive_3 := fun _ _ => True) (t := t)
  all_goals try (intros; exact True.intro)
  case arrow =>
    intro pp a b _ _
    cases pp
    · intro d r found input out value sub check
      cases Option.some.inj found
      exact ⟨arrow_domain_transfer sub check,arrow_result_transfer sub⟩
    · exact trivial
  case never =>
    intro pp
    cases pp
    · intro d r found input out value sub check
      cases Option.some.inj found
      exact ⟨⟨check.1,trivial,Ground.type_any CastTable.empty value⟩,
        never_subtype out sub.2.1.2⟩
    · exact trivial
  case union =>
    intro l r left right a b hit input output value sub accepted
    cases vl : callableView l with
    | none => simp [callableView,vl] at hit
    | some lr =>
      obtain ⟨dl,rl⟩ := lr
      cases vr : callableView r with
      | none => simp [callableView,vl,vr] at hit
      | some rr =>
        obtain ⟨dr,rr⟩ := rr
        have eq : (Ty.inter dl dr,Ty.union rl rr) = (a,b) := by
          simpa [callableView,vl,vr,Polarity.flip] using hit
        cases eq
        obtain ⟨leftSub,rightSub⟩ := (DeferredCase.subtype_union_iff _ _ _).mp sub
        obtain ⟨callL,outL⟩ := left _ _ vl _ _ _ leftSub accepted
        obtain ⟨callR,outR⟩ := right _ _ vr _ _ _ rightSub accepted
        exact ⟨⟨accepted.1,⟨callL.2.1,callR.2.1⟩,
          (Ground.type_inter _ _ _ _).mpr ⟨callL.2.2,callR.2.2⟩⟩,
          (DeferredCase.subtype_union_iff _ _ _).mpr ⟨outL,outR⟩⟩
  all_goals
    intro p
    cases p <;> intros <;> first | exact True.intro | simp [CallablePrincipal,callableView]

private theorem emitForCall_principal (f a s : Scheme) (read : emitForCall f a = some s)
    (fnTy value : MonoTy) (input : Demand) (output : MonoTy)
    (fnInst : f.Instance fnTy) (argInst : a.Instance value)
    (known : Subtype fnTy (.arrow input output))
    (fits : Accepts CastTable.empty value input) :
    ∃ result, s.Instance result ∧ Subtype result output := by
  obtain ⟨virtual,chosen,emitted⟩ := Option.bind_eq_some_iff.mp read
  obtain ⟨dom,out,fromBody,rfl⟩ := fromView_description f virtual chosen
  obtain ⟨valid,x,coh,bounds,body⟩ := fnInst
  have opened := callableView_subst x f.body dom out fromBody
  obtain ⟨fitsActual,below⟩ := callable_principal (f.body.subst x)
    (dom.subst x) (out.subst x) opened input output value (body.symm ▸ known) fits
  have both := (callable_sound (f.body.subst x) _ _ opened).1.mp (body.symm ▸ valid)
  have virt : (⟨f.parameters,f.bounds,.arrow dom out⟩ : Scheme).Instance
      (.arrow (dom.subst x) (out.subst x)) := by
    refine ⟨both,x,coh,?_,rfl⟩
    intro row member
    cases row <;> exact bounds _ member
  exact ⟨_,(emit_instance_iff _ _ _ emitted _).mpr ⟨_,value,virt,argInst,fitsActual⟩,below⟩

end Application

private def ApplicationInversion (enums : List EnumDecl) (ctx : List Binding) (e : Expr) :
    {p : Polarity} → Ty Empty p → Prop
  | .producer, ty => ∀ fn arg, e = .app fn arg →
      ∃ input : Demand, ∃ output : MonoTy,
        LocalTyping enums ctx fn (Ty.arrow (p := .producer) input output) ∧
        LocalTyping enums ctx arg input ∧ (output = ty ∨ Subtype output ty)
  | .demand, _ => True

private theorem not_app_inversion {enums : List EnumDecl} {ctx : List Binding} {e : Expr}
    {p : Polarity} {t : Ty Empty p} (notApp : ∀ f a, e ≠ .app f a) :
    ApplicationInversion enums ctx e t := by
  cases p
  · intro f a h
    exact False.elim (notApp f a h)
  · exact True.intro

private theorem invert_application {enums : List EnumDecl} {ctx : List Binding}
    {e : Expr} {p : Polarity} {ty : Ty Empty p} (typed : LocalTyping enums ctx e ty) :
    ApplicationInversion enums ctx e ty := by
  induction typed using LocalTyping.rec
    (motive_2 := fun _ {_} _ _ => True) (motive_3 := fun _ _ _ _ => True)
    (motive_4 := fun _ _ _ _ _ => True)
  all_goals try (intros; exact True.intro)
  case app _ fn arg input output hf ha _ _ =>
    intro f a hit
    cases hit
    exact ⟨input,output,hf,ha,.inl rfl⟩
  case subsume _ _ _ _ _ sub ih =>
    intro fn arg hit
    obtain ⟨input,output,hf,ha,h⟩ := ih fn arg hit
    refine ⟨input,output,hf,ha,.inr ?_⟩
    rcases h with rfl | h
    · exact sub
    · exact subTrans h sub
  all_goals apply not_app_inversion; intro _ _ impossible; contradiction

private def AppOrAtom (e : Expr) : Prop :=
  Atomic e ∨ (∃ f a, e = .app f a) ∨ (∃ scrutinee arms, e = .caseE scrutinee arms) ∨ (∃ body, e = .lam body)

private theorem invert_checked {env : Env} {e : Expr} {d : Demand}
    (shape : AppOrAtom e)
    (typed : LocalTyping env.enums (env.locals.map Binding.signature) e d) :
    ∃ v, Typing env e v ∧ Accepts CastTable.empty v d := by
  cases typed
  case var found typed =>
    rename_i i b
    rw [List.getElem?_map] at found
    cases hit : env.locals[i]? with
    | none => simp [hit] at found
    | some sig =>
      have eq : Binding.signature sig = b := by simpa [hit] using found
      subst b
      cases typed
  case check source fit => exact ⟨_,source,fit⟩
  all_goals rcases shape with h | ⟨_,_,h⟩ | ⟨_,_,h⟩ | ⟨_,h⟩
  all_goals first | exact False.elim h | contradiction

private theorem emit_of_ground_arrow (f a : Scheme) (closed : f.parameters = 0)
    (input : Demand) (result : MonoTy) (inst : f.Instance (.arrow input result)) :
    ∃ s, Application.emit f a = some s := by
  have body := zero_instance_eq closed inst
  unfold Application.emit
  cases h : f.body <;> simp only [h,Ty.subst] at body ⊢
  all_goals try contradiction
  case param i => exact Fin.elim0 (i.cast closed)
  case arrow => exact ⟨_,rfl⟩

/-- A syntax-directed candidate type computed from closed atom signatures
and arrow result shapes only. There is deliberately no premise that an
argument fits: that is the work of the verified ground checker. -/
inductive GroundShape (env : Env) : Expr → MonoTy → Prop where
  | atomic {e : Expr} (s : Scheme) (atom : Atomic e) (read : inferAtom env e = .ok s)
      (closed : s.parameters = 0) : GroundShape env e (s.body.subst (Ground.zeroAssignment closed))
  | app {f a : Expr} {d : Demand} {b v : MonoTy} :
      GroundShape env f (.arrow d b) → GroundShape env a v → GroundShape env (.app f a) b
  | appBottom {f a : Expr} {v : MonoTy} :
      GroundShape env f .never → GroundShape env a v → GroundShape env (.app f a) .never

private theorem shaped_node {env : Env} {e : Expr} {t : MonoTy}
    (shape : GroundShape env e t) : AppOrAtom e := by
  cases shape with
  | atomic _ atom _ _ => exact .inl atom
  | app | appBottom => exact .inr (.inl ⟨_,_,rfl⟩)

/-- The inferred actual ground result is an instance of the returned
packet and is below every declarative result. The shape condition
permits all closed atom signatures, but only applications with an
arrow-shaped raw callee. Bottom subsumed to an arrow and open-name
applications are not covered by this theorem. -/
theorem infer_ground_principal (env : Env) (e : Expr) (raw target : MonoTy)
    (shape : GroundShape env e raw) (typed : Typing env e target) :
    ∃ s, infer env e = .ok s ∧ s.parameters = 0 ∧ s.Instance raw ∧ Subtype raw target := by
  induction shape generalizing target with
  | atomic s atom read closed =>
    obtain ⟨found,t,ok,inst,low⟩ := inferAtom_principal env _ target atom typed
    have same : found = s := Except.ok.inj (ok.symm.trans read)
    subst found
    have eq := zero_instance_eq closed inst
    rw [← eq] at inst low
    exact ⟨s,(infer_atomic_same _ _ atom).trans read,closed,inst,low⟩
  | @app f a d b v sf sa ihf iha =>
    obtain ⟨input,output,ft,at_,small⟩ := invert_application typed f a rfl
    obtain ⟨w,atw,required⟩ := invert_checked (shaped_node sa) at_
    obtain ⟨l,lr,lz,li,ll⟩ := ihf _ ft
    obtain ⟨r,rr,rz,ri,rl⟩ := iha w atw
    obtain ⟨s,emitted⟩ := emit_of_ground_arrow l r lz d b li
    have fits : Accepts CastTable.empty v d :=
      arrow_domain_transfer ll (rl.2.2 CastTable.empty input required)
    refine ⟨s,(infer_ground_application_iff env f a l r s lr rr lz rz emitted).mpr
      ⟨d,v,b,li,ri,fits⟩,by simp [application_parameters l r s emitted,lz,rz],
      (Application.emit_instance_iff l r s emitted b).mpr ⟨d,v,li,ri,fits⟩,
      ?_⟩
    rcases small with rfl | small
    · exact arrow_result_transfer ll
    · exact subTrans (arrow_result_transfer ll) small

  | @appBottom f a v sf sa ihf iha =>
    obtain ⟨input,output,ft,at_,small⟩ := invert_application typed f a rfl
    obtain ⟨w,atw,_⟩ := invert_checked (shaped_node sa) at_
    obtain ⟨l,lr,lz,li,ll⟩ := ihf _ ft
    obtain ⟨r,rr,_,_,_⟩ := iha w atw
    refine ⟨bottomScheme,by simp [infer,lr,rr,zero_never_iff l lz li],rfl,bot_instance,?_⟩
    rcases small with rfl | small
    · exact never_subtype output ll.2.1.2
    · exact never_subtype _ small.2.1

#print axioms infer_ground_principal


/-- Ground here describes the annotations read at the leaves, not
a prior success assumption on applications or their argument checks. -/
inductive GroundCore (env : Env) : Expr → Prop where
  | atomic {e : Expr} (s : Scheme) (atom : Atomic e) (read : inferAtom env e = .ok s)
      (closed : s.parameters = 0) : GroundCore env e
  | app {f a : Expr} : GroundCore env f → GroundCore env a → GroundCore env (.app f a)

private theorem core_node {env : Env} {e : Expr} (h : GroundCore env e) : AppOrAtom e := by
  cases h with
  | atomic _ atom _ _ => exact .inl atom
  | app => exact .inr (.inl ⟨_,_,rfl⟩)

/-- Only the successive codomains need this fact. We do not assert a
union-free language or exclude unions inside declarative weakenings. -/
private def concreteSpine {p : Polarity} (t : Ty Empty p) : Prop :=
  match t with
  | .union _ _ => False
  | .arrow _ r => concreteSpine r
  | _ => True
termination_by structural t

private theorem annotation_spine {n : Nat} (closed : n = 0) (x : Assignment n)
    (a : AnnotationTy (Fin n)) : concreteSpine (positive x a) := by
  cases a
  case param i => exact Fin.elim0 (i.cast closed)
  case arrow required out =>
    simpa only [positive,AnnotationTy.toTy,Ty.subst,concreteSpine] using
      annotation_spine closed x out
  all_goals simp only [positive,AnnotationTy.toTy,Ty.subst,concreteSpine]
termination_by structural a

private theorem atom_concrete (env : Env) (expr : Expr) (s : Scheme)
    (read : inferAtom env expr = .ok s) (closed : s.parameters = 0) :
    concreteSpine (s.body.subst (Ground.zeroAssignment closed)) := by
  cases expr <;> try (simp [inferAtom] at read)
  case var j =>
    cases h : env.locals[j]? with
    | none => simp [h] at read
    | some sig =>
      have eq : signatureScheme sig = s := by simpa [h] using read
      subst s
      exact annotation_spine closed _ sig.body
  case lit value =>
    have eq : literalScheme value = s := by simpa [inferAtom] using read
    subst s
    cases value <;> simp only [literalScheme,Ty.subst,concreteSpine]
  case ctor f t =>
    cases found : env.enums[f]? with
    | none => simp [found] at read
    | some decl =>
      cases args : decl.constructors[t]? with
      | none => simp [found,args] at read
      | some payload =>
        have eq : signatureScheme (decl.signature f payload) = s := by simpa [found,args] using read
        subst s
        exact annotation_spine closed _ (decl.signature f payload).body

private theorem shaped_concrete {env : Env} {e : Expr} {t : MonoTy} (h : GroundShape env e t) :
    concreteSpine t := by
  induction h with
  | atomic s _ read closed => exact atom_concrete env _ s read closed
  | app _ _ groundF _ => exact groundF
  | appBottom => simp only [concreteSpine]

private theorem raw_callable {t : MonoTy} {d : Demand} {r : MonoTy} (plain : concreteSpine t)
    (weaken : Subtype t (.arrow d r)) : t = .never ∨ ∃ a b, t = .arrow a b := by
  have check : Accepts CastTable.empty (.arrow d r) (.arrow .never .any) :=
    ⟨weaken.2.1,⟨trivial,trivial⟩,
     Ground.arrow_backward d r .never .any (Ground.type_never CastTable.empty d)
       (fun table => Ground.type_any table r) CastTable.empty⟩
  have result := weaken.2.2 CastTable.empty _ check
  have call := result.2.2 0 (.call .never .trivial) ⟨trivial,trivial⟩
  cases t
  case never => exact .inl rfl
  case arrow a b => exact .inr ⟨a,b,rfl⟩
  case union => exact False.elim plain
  case param none => exact nomatch none
  case tycon family args =>
    cases args <;> exact False.elim call
  all_goals exact False.elim call

/-- Full existence and principality for the closed-signature
atom/application grammar, measured against the original typing relation
including arbitrary subsumption. In particular there is no arrow-shape
or argument-fit assumption on the source expression. -/
theorem infer_ground_core_principal (env : Env) (e : Expr) (target : MonoTy)
    (core : GroundCore env e) (typed : Typing env e target) :
    ∃ raw, GroundShape env e raw ∧ ∃ s,
      infer env e = .ok s ∧ s.parameters = 0 ∧ s.Instance raw ∧ Subtype raw target := by
  induction core generalizing target with
  | atomic s atom hit closed =>
    let proof := GroundShape.atomic s atom hit closed
    exact ⟨_,proof,infer_ground_principal env _ _ target proof typed⟩
  | @app f a cf ca ihf iha =>
    obtain ⟨input,output,ft,at_,_⟩ := invert_application typed f a rfl
    obtain ⟨w,aw,_⟩ := invert_checked (core_node ca) at_
    obtain ⟨rawF,sf,_,_,_,_,lowF⟩ := ihf _ ft
    obtain ⟨rawA,sa,_⟩ := iha w aw
    rcases raw_callable (shaped_concrete sf) lowF with rfl | ⟨need,out,rfl⟩
    · let proof := GroundShape.appBottom sf sa
      exact ⟨_,proof,infer_ground_principal env _ _ target proof typed⟩
    · let proof := GroundShape.app sf sa
      exact ⟨_,proof,infer_ground_principal env _ _ target proof typed⟩

theorem infer_ground_core_complete (env : Env) (e : Expr) (target : MonoTy)
    (core : GroundCore env e) (typed : Typing env e target) :
    ∃ s, infer env e = .ok s := by
  obtain ⟨_,_,s,hit,_,_,_⟩ := infer_ground_core_principal env e target core typed
  exact ⟨s,hit⟩

#print axioms infer_ground_core_principal
#print axioms infer_ground_core_complete


private theorem supported_demands {n : Nat} {rows : List (Bound (Fin n))}
    (only : DemandRows rows) (r : Bound (Fin n)) (mem : r ∈ rows) :
    Ground.supported r := by
  have h := only r mem
  cases r with
  | subtype | within => contradiction
  | accepts => exact True.intro

private theorem canon_renamed {n m : Nat} (ren : Fin n → Fin m)
    {p : Polarity} (t : Ty (Fin n) p) :
    (Application.rename ren t).subst (Ground.anyAssignment m) =
      t.subst (Ground.anyAssignment n) :=
  Application.subst_rename ren _ t

private theorem canonical_of_bare_parameter (f a s : Scheme)
    (name : Fin f.parameters) (out : Ty (Fin f.parameters) .producer)
    (arrow : f.body = .arrow (.param name) out)
    (hit : Application.emit f a = some s)
    (onlyF : DemandRows f.bounds) (onlyA : DemandRows a.bounds)
    (okF : Ground.checkCanonical f = true) (okA : Ground.checkCanonical a = true) :
    Ground.checkCanonical s = true := by
  have partsF := (Ground.certificate_iff f _ (supported_demands onlyF)).mp okF
  have partsA := (Ground.certificate_iff a _ (supported_demands onlyA)).mp okA
  have only := application_rows f a s onlyF onlyA hit
  unfold Application.emit at hit
  rw [arrow] at hit
  cases hit
  let packet := Application.packet f a (.param name) out
  let x := Ground.anyAssignment packet.parameters
  have normalized : (Centers.normalizeScheme packet).bounds = packet.bounds :=
    normalize_demands _ (fun b mem => by
      rcases List.mem_cons.mp mem with rfl | tail
      · exact True.intro
      · rcases List.mem_append.mp tail with left | right
        · obtain ⟨r,hr,rfl⟩ := List.mem_map.mp left
          exact mapped_demand _ r (onlyF r hr)
        · obtain ⟨r,hr,rfl⟩ := List.mem_map.mp right
          exact mapped_demand _ r (onlyA r hr))
  apply (Ground.certificate_iff (Centers.normalizeScheme packet) x (supported_demands only)).mpr
  constructor
  · have outOK := partsF.1
    rw [arrow] at outOK
    change (Ty.any : Demand).Valid ∧ (out.subst (Ground.anyAssignment f.parameters)).Valid at outOK
    change ((Application.rename (Application.left a.parameters) out).subst
      (Ground.anyAssignment (f.parameters + a.parameters))).Valid
    rw [canon_renamed]
    exact outOK.2
  · intro row Hr
    rw [normalized] at Hr
    rcases List.mem_cons.mp Hr with rfl | tail
    · change Accepts CastTable.empty
        ((Application.rename (Application.right f.parameters) a.body).subst
          (Ground.anyAssignment (f.parameters + a.parameters))) .any
      rw [canon_renamed]
      exact ⟨partsA.1,trivial,Ground.type_any CastTable.empty _⟩
    · rcases List.mem_append.mp tail with hl | hr
      · obtain ⟨b,mem,rfl⟩ := List.mem_map.mp hl
        exact (Application.holds_renamed (Application.left a.parameters) x b).mpr (partsF.2 b mem)
      · obtain ⟨b,mem,rfl⟩ := List.mem_map.mp hr
        exact (Application.holds_renamed (Application.right f.parameters) x b).mpr (partsA.2 b mem)

/-- The all-any certificate is exact for a bare-parameter next input:
if both child packets have canonical certificates, this application
returns the entire emitted scheme. Its inherited rows are checked
at that same assignment. No
quantifier is replaced by any in the actual returned packet. -/
theorem infer_bare_parameter_application (env : Env) (fn arg : Expr) (f a s : Scheme)
    (name : Fin f.parameters) (result : Ty (Fin f.parameters) .producer)
    (outF : infer env fn = .ok f) (outA : infer env arg = .ok a)
    (certF : Ground.checkCanonical f = true) (certA : Ground.checkCanonical a = true)
    (arrow : f.body = .arrow (.param name) result) (hit : Application.emit f a = some s) :
    infer env (.app fn arg) = .ok s := by
  have verified := canonical_of_bare_parameter f a s name result arrow hit
    (safe_return env fn f outF).2 (safe_return env arg a outA).2 certF certA
  have checked : checkCallPacket s = true := checkCallPacket_of_old s (Bool.or_eq_true_iff.mpr (.inl verified))
  simp [infer,outF,outA,emit_not_never f a s hit,Application.emitForCall_of_emit f a s hit,checked]

#print axioms Ground.checkCanonical
#print axioms infer_bare_parameter_application


private theorem arrow_instances (f : Scheme) {t : MonoTy}
    (d : Ty (Fin f.parameters) .demand) (r : Ty (Fin f.parameters) .producer)
    (shape : f.body = .arrow d r) (inst : f.Instance t) :
    ∃ input : Demand, ∃ result : MonoTy, t = .arrow input result := by
  obtain ⟨_,x,_,_,eq⟩ := inst
  rw [shape] at eq
  exact ⟨d.subst x,r.subst x,eq.symm⟩

private theorem atomic_application_packet (env : Env) (fn arg : Expr) (f : Scheme)
    (domain : Ty (Fin f.parameters) .demand) (out : Ty (Fin f.parameters) .producer)
    (atom : Atomic fn) (read : inferAtom env fn = .ok f)
    (arrow : f.body = .arrow domain out) (core : GroundCore env arg)
    (target : MonoTy) (typed : Typing env (.app fn arg) target) :
    ∃ a s inst, infer env arg = .ok a ∧ a.parameters = 0 ∧
      Application.emit f a = some s ∧ s.Instance inst ∧ Subtype inst target := by
  obtain ⟨input,output,ft,at_,small⟩ := invert_application typed fn arg rfl
  obtain ⟨w,aw,req⟩ := invert_checked (core_node core) at_
  obtain ⟨f',u,returned,fi,subF⟩ := inferAtom_principal env fn _ atom ft
  have eq : f' = f := Except.ok.inj (returned.symm.trans read)
  subst f'
  obtain ⟨rawIn,rawOut,rfl⟩ := arrow_instances f domain out arrow fi
  obtain ⟨v,_,a,gotA,zeroA,ai,subA⟩ := infer_ground_core_principal env arg w core aw
  have permits := arrow_domain_transfer subF (subA.2.2 CastTable.empty input req)
  let s := Centers.normalizeScheme (Application.packet f a domain out)
  have emitted : Application.emit f a = some s := by rw [Application.emit,arrow]
  have inst := (Application.emit_instance_iff f a s emitted rawOut).mpr ⟨rawIn,v,fi,ai,permits⟩
  refine ⟨a,s,rawOut,gotA,zeroA,emitted,inst,?_⟩
  rcases small with rfl | small
  · exact arrow_result_transfer subF
  · exact subTrans (arrow_result_transfer subF) small

/-- Whenever a call of an atomic arrow signature on a closed-core
argument actually returns, its packet is principal against every
declarative target. This includes successful point-captured calls,
but it says nothing about whether all typable open calls return. -/
theorem infer_certified_arrow_principal (env : Env) (fn arg : Expr) (f ret : Scheme)
    (domain : Ty (Fin f.parameters) .demand) (out : Ty (Fin f.parameters) .producer)
    (atom : Atomic fn) (read : inferAtom env fn = .ok f)
    (arrow : f.body = .arrow domain out) (core : GroundCore env arg)
    (returned : infer env (.app fn arg) = .ok ret)
    (target : MonoTy) (typed : Typing env (.app fn arg) target) :
    ∃ inst, ret.Instance inst ∧ Subtype inst target := by
  obtain ⟨a,s,inst,gotA,_,emit,ok,low⟩ :=
    atomic_application_packet env fn arg f domain out atom read arrow core target typed
  have gotF := (infer_atomic_same env fn atom).trans read
  have eq : s = ret := by
    cases checked : checkCallPacket s <;>
      simp [infer,gotF,gotA,Application.emitForCall_of_emit f a s emit,emit_not_never f a s emit,checked] at returned
    exact returned
  exact ⟨inst,eq ▸ ok,low⟩

/-- Bare-parameter input proves nonemptiness with the canonical
assignment. Generality still comes from the original packet, not
from the single assignment that certified its existence. -/
theorem infer_bare_parameter_principal (env : Env) (fn arg : Expr) (f : Scheme)
    (name : Fin f.parameters) (out : Ty (Fin f.parameters) .producer)
    (atom : Atomic fn) (read : inferAtom env fn = .ok f)
    (arrow : f.body = .arrow (.param name) out) (core : GroundCore env arg)
    (target : MonoTy) (typed : Typing env (.app fn arg) target) :
    ∃ s inst, infer env (.app fn arg) = .ok s ∧ s.Instance inst ∧ Subtype inst target := by
  obtain ⟨a,s,inst,gotA,zeroA,emit,ok,low⟩ :=
    atomic_application_packet env fn arg f (.param name) out atom read arrow core target typed
  have gotF := (infer_atomic_same env fn atom).trans read
  have certA := (Ground.canonical_closed a zeroA
    (supported_demands (safe_return env arg a gotA).2)).mpr (infer_sound env arg a gotA).1
  exact ⟨s,inst,infer_bare_parameter_application env fn arg f a s name out gotF gotA
    (Ground.any_atom env fn f read) certA arrow emit,ok,low⟩

#print axioms infer_certified_arrow_principal
#print axioms infer_bare_parameter_principal


namespace Ground

/-- Two opportunities to anchor the same name can be compared by the
closed polar checker. It is not correct to allocate a different
centre at each occurrence. -/
theorem common_point_iff (a b : MonoTy) (u v : Demand)
    (left : Mirrored a u) (_right : Mirrored b v) :
    (guarantees a v && guarantees b u) = true ↔
      ∃ p : MonoTy, ∃ d : Demand, Mirrored p d ∧
      ∀ t, Guarantees t a d ∧ Guarantees t p u ∧ Guarantees t b d ∧ Guarantees t p v := by
  rw [Bool.and_eq_true,guarantees_all_iff,guarantees_all_iff]
  constructor
  · rintro ⟨av,bu⟩
    exact ⟨a,u,left,fun t => ⟨fun n q h => (left.2.2 t n q).mpr h,
      fun n q h => (left.2.2 t n q).mpr h,bu t,av t⟩⟩
  · rintro ⟨p,d,centre,cross⟩
    exact ⟨fun t n q qv => (cross t).1 n q ((centre.2.2 t n q).mp ((cross t).2.2.2 n q qv)),
      fun t n q qu => (cross t).2.2.1 n q ((centre.2.2 t n q).mp ((cross t).2.1 n q qu))⟩

#print axioms point_anchor_iff
#print axioms common_point_iff

end Ground

namespace Ground

/-- Complete finite test for one anchored centre against *closed*
additional intervals. The lower and upper endpoints in this list do
not themselves depend on the centre. -/
def anchoredIntervals (pointP : MonoTy) (pointD : Demand)
    (bounds : List (MonoTy × Demand)) : Bool :=
  bounds.all fun (lo,hi) =>
    validTy lo && validTy hi && guarantees lo pointD && guarantees pointP hi

theorem anchored_intervals_iff (a : MonoTy) (u : Demand)
    (point : Mirrored a u) (bounds : List (MonoTy × Demand)) :
    anchoredIntervals a u bounds = true ↔
      ∃ p : MonoTy, ∃ d : Demand, Mirrored p d ∧
        (∀ t, Guarantees t a d ∧ Guarantees t p u) ∧
        ∀ lo hi, (lo,hi) ∈ bounds → lo.Valid ∧ hi.Valid ∧
          ∀ t, Guarantees t lo d ∧ Guarantees t p hi := by
  constructor
  · intro ok
    refine ⟨a,u,point,(fun t => ⟨fun n q h => (point.2.2 t n q).mpr h,
      fun n q h => (point.2.2 t n q).mpr h⟩),?_⟩
    intro lo hi mem
    have h := List.all_eq_true.mp ok (lo,hi) mem
    simp only [Bool.and_eq_true,valid_iff,guarantees_all_iff] at h
    exact ⟨h.1.1.1,h.1.1.2,fun t => ⟨h.1.2 t,h.2 t⟩⟩
  · rintro ⟨p,d,centre,cut,rest⟩
    apply List.all_eq_true.mpr
    rintro ⟨lo,hi⟩ mem
    obtain ⟨lv,hv,rows⟩ := rest lo hi mem
    simp only [Bool.and_eq_true,valid_iff,guarantees_all_iff]
    refine ⟨⟨⟨lv,hv⟩,?_⟩,?_⟩
    · intro t n q h
      exact (rows t).1 n q ((centre.2.2 t n q).mp ((cut t).2 n q h))
    · intro t n q h
      exact (cut t).1 n q ((centre.2.2 t n q).mp ((rows t).2 n q h))

#print axioms anchoredIntervals
#print axioms anchored_intervals_iff

end Ground

namespace Ground

/-- An argument of type (a -> a) fixes the two views of a shared
parameter in a requirement (p -> d), just as a genuine invariant
point does. The input comparison reverses and the output comparison
does not. Exact closed polar transport upgrades both to all tables. -/
theorem endomorphism_anchor_iff (lo p : MonoTy) (hi d : Demand)
    (point : Mirrored lo hi) (pOK : p.Valid) (dOK : d.Valid)
    (coherence : ∀ t, Guarantees t d p) :
    Accepts CastTable.empty (.arrow hi lo) (.arrow p d) ↔
      (∀ t n q, Probe.holdsAt t n p q ↔ Probe.holdsAt t n lo q) ∧
      (∀ t n q, Probe.holdsAt t n d q ↔ Probe.holdsAt t n hi q) := by
  have transfer :
      Accepts CastTable.empty (.arrow hi lo) (.arrow p d) ↔
      (∀ table, Guarantees table lo d) ∧ (∀ table, Guarantees table p hi) := by
    constructor
    · intro success
      have paired := arrow_forward hi lo p d success.2.2
      exact ⟨(closed_polar_all_iff lo d).mp paired.2,(closed_polar_all_iff p hi).mp paired.1⟩
    · rintro ⟨out,front⟩
      exact ⟨⟨point.2.1,point.1⟩,⟨pOK,dOK⟩,arrow_backward hi lo p d
        (front CastTable.empty) out CastTable.empty⟩
  have pairs := point_anchor_iff CastTable.empty lo p hi d point coherence .nil .nil
  rw [Applied.inv_iff] at pairs
  have common := Applied.nil_holds CastTable.empty
  rw [transfer]
  constructor
  · intro h
    have read := pairs.mp ⟨h.1,h.2,common⟩
    exact ⟨read.1,read.2.1⟩
  · intro h
    have read := pairs.mpr ⟨h.1,h.2,common⟩
    exact ⟨read.1,read.2.1⟩

#print axioms endomorphism_anchor_iff

end Ground

namespace Ground

private def appendDemandFields {p : Polarity} :
    RecordTy Empty p → RecordTy Empty p → RecordTy Empty p
  | .nil, right => right
  | .cons k a rest, right => .cons k a (appendDemandFields rest right)

private theorem field_lookup_append {p : Polarity} (left right : RecordTy Empty p) (key : Nat) :
    fieldAt (appendDemandFields left right) key = (fieldAt left key).or (fieldAt right key) := by
  induction left using RecordTy.rec (motive_1 := fun _ _ => True) (motive_2 := fun _ _ => True)
  all_goals try (intros; exact True.intro)
  case nil => rfl
  case cons mode k a tail _ ih =>
    by_cases eq : k = key
    · simp [appendDemandFields,fieldAt,eq]
    · simpa [appendDemandFields,fieldAt,eq] using (ih right)

/-- Record requirements with compatible overlapping fields can be
combined before selecting a shared centre. In particular disjoint
field labels can always be concatenated. Neither direction chooses
an endpoint separately for each original requirement. -/
theorem merged_record_requirements_iff (t : CastTable) (source : MonoTy)
    (left right : RecordTy Empty .demand)
    (compatible : ∀ k a b, fieldAt left k = some a → fieldAt right k = some b → a = b) :
    Guarantees t source (.record (appendDemandFields left right)) ↔
      Guarantees t source (.record left) ∧ Guarantees t source (.record right) := by
  constructor
  · intro check
    constructor
    · intro n q needed
      apply check n q
      cases q <;> try (cases n <;> exact needed)
      case field key test =>
        obtain ⟨a,hit,h⟩ := (readField left key t n test).mp needed
        exact (readField _ key t n test).mpr ⟨a,by simp [field_lookup_append,hit],h⟩
    · intro n q needed
      apply check n q
      cases q <;> try (cases n <;> exact needed)
      case field key test =>
        obtain ⟨b,hit,h⟩ := (readField right key t n test).mp needed
        cases atLeft : fieldAt left key with
        | none => exact (readField _ key t n test).mpr ⟨b,by simp [field_lookup_append,atLeft,hit],h⟩
        | some a =>
            have eq := compatible key a b atLeft hit
            exact (readField _ key t n test).mpr ⟨b,by simp [field_lookup_append,atLeft,eq],h⟩
  · rintro ⟨l,r⟩ n q need
    cases q <;> try (cases n <;> exact l _ _ need)
    case field key test =>
      obtain ⟨term,hit,seen⟩ := (readField _ key t n test).mp need
      rw [field_lookup_append] at hit
      cases atLeft : fieldAt left key with
      | none =>
        exact r n (.field key test) ((readField _ key t n test).mpr
          ⟨term,by simpa [atLeft] using hit,seen⟩)
      | some a =>
        exact l n (.field key test) ((readField _ key t n test).mpr
          ⟨term,by simpa [atLeft] using hit,seen⟩)

#print axioms merged_record_requirements_iff

end Ground

namespace Ground

private theorem compiled_fields_append {n : Nat} (x : Assignment n) (p : Polarity)
    (left right : List (Nat × AnnotationTy (Fin n))) :
    fieldView x p (left ++ right) =
      appendDemandFields (fieldView x p left) (fieldView x p right) := by
  induction left with
  | nil => rfl
  | cons front more ih =>
      rcases front with ⟨key,value⟩
      change RecordTy.cons key ((value.toTy p).subst x) (fieldView x p (more ++ right)) =
        RecordTy.cons key ((value.toTy p).subst x)
          (appendDemandFields (fieldView x p more) (fieldView x p right))
      rw [ih]

/-- This is the annotation-level operation used to merge proposed
record upper fields. On compatible overlap it has the same
observation requirements as the two separate endpoints. -/
theorem merged_annotation_requirements_iff (t : CastTable) (source : MonoTy)
    (left right : List (Nat × AnnotationTy (Fin 0)))
    (compatible : ∀ k a b,
      fieldAt (fieldView (anyAssignment 0) .demand left) k = some a →
      fieldAt (fieldView (anyAssignment 0) .demand right) k = some b → a = b) :
    Guarantees t source (negative (anyAssignment 0) (.record (left ++ right))) ↔
      Guarantees t source (negative (anyAssignment 0) (.record left)) ∧
      Guarantees t source (negative (anyAssignment 0) (.record right)) := by
  change Guarantees t source (.record (fieldView (anyAssignment 0) .demand (left ++ right))) ↔
    Guarantees t source (.record (fieldView (anyAssignment 0) .demand left)) ∧
    Guarantees t source (.record (fieldView (anyAssignment 0) .demand right))
  rw [compiled_fields_append]
  exact merged_record_requirements_iff _ _ _ _ compatible

#print axioms merged_annotation_requirements_iff

end Ground




private def ReturnPrincipal (env : Env) (e : Expr) : Prop :=
  ∀ s, infer env e = .ok s → ∀ target, Typing env e target →
    ∃ inst, s.Instance inst ∧ Subtype inst target

private theorem principal_atom_return (env : Env) (e : Expr) (atom : Atomic e) :
    ReturnPrincipal env e := by
  intro s hs t ht
  obtain ⟨q,i,ok,inst,below⟩ := infer_atomic_principal env e t atom ht
  cases Except.ok.inj (ok.symm.trans hs)
  exact ⟨i,inst,below⟩

private def CaseInversion (enums : List EnumDecl) (ctx : List Binding) (e : Expr) :
    {p : Polarity} → Ty Empty p → Prop
  | .producer, t => ∀ source arms, e = .caseE source arms →
    ∃ input output, LocalTyping enums ctx source input ∧
      ArmsTyping enums ctx input arms output ∧ (output = t ∨ Subtype output t)
  | .demand, _ => True

private theorem no_case_inversion {enums : List EnumDecl} {ctx : List Binding} {e : Expr}
    {p : Polarity} {t : Ty Empty p} (h : ∀ source arms, e ≠ .caseE source arms) :
    CaseInversion enums ctx e t := by
  cases p
  · intro source arms eq
    exact False.elim (h source arms eq)
  · exact True.intro

private theorem invert_case {enums : List EnumDecl} {ctx : List Binding}
    {e : Expr} {p : Polarity} {ty : Ty Empty p} (typed : LocalTyping enums ctx e ty) :
    CaseInversion enums ctx e ty := by
  induction typed using LocalTyping.rec
    (motive_2 := fun _ {_} _ _ => True) (motive_3 := fun _ _ _ _ => True)
    (motive_4 := fun _ _ _ _ _ => True)
  all_goals try (intros; exact True.intro)
  case caseE _ source input arms out sourceTyped _ _ typings _ _ =>
    intro chosen lines same
    cases same
    exact ⟨input,out,sourceTyped,typings,.inl rfl⟩
  case subsume _ _ _ _ _ below ih =>
    intro source arms hit
    obtain ⟨input,output,source,all,h⟩ := ih source arms hit
    refine ⟨input,output,source,all,.inr ?_⟩
    rcases h with rfl | sub
    · exact below
    · exact subTrans sub below
  all_goals apply no_case_inversion; intro _ _ impossible; contradiction

namespace DeferredCase

/-- The centre actually selected by a constructor pattern: at each
invariant position both views are valid and the demand view guarantees
the producer view. Producer-to-demand agreement is *not* a premise. -/
inductive InvariantCentres : TyArgs Empty .producer → TyArgs Empty .demand → Prop
  | nil : InvariantCentres .nil .nil
  | inv {p : MonoTy} {d : Demand} {ps : TyArgs Empty .producer} {ds : TyArgs Empty .demand} :
      p.Valid → d.Valid → (∀ t, Guarantees t d p) → InvariantCentres ps ds →
        InvariantCentres (.inv p d ps) (.inv p d ds)

/-- A scrutinee that already knows its coherent points in both
polarities, not an arbitrary overlapping interval. -/
inductive InvariantPoints : TyArgs Empty .producer → TyArgs Empty .demand → Prop
  | nil : InvariantPoints .nil .nil
  | inv {p : MonoTy} {d : Demand} {ps : TyArgs Empty .producer} {ds : TyArgs Empty .demand} :
      Mirrored p d → InvariantPoints ps ds → InvariantPoints (.inv p d ps) (.inv p d ds)

inductive CentreAgreement : TyArgs Empty .producer → TyArgs Empty .demand →
    TyArgs Empty .producer → TyArgs Empty .demand → Prop
  | nil : CentreAgreement .nil .nil .nil .nil
  | inv {p r : MonoTy} {d q : Demand} {ps rs : TyArgs Empty .producer}
      {ds qs : TyArgs Empty .demand} :
      (∀ tab n probe, Probe.holdsAt tab n p probe ↔ Probe.holdsAt tab n r probe) →
      (∀ tab n probe, Probe.holdsAt tab n d probe ↔ Probe.holdsAt tab n q probe) →
      CentreAgreement ps ds rs qs → CentreAgreement (.inv p d ps) (.inv p d ds)
        (.inv r q rs) (.inv r q qs)

private theorem opened_spine_checks {target normal : TyArgs Empty .producer}
    {demand : TyArgs Empty .demand} (proposed : InvariantCentres normal demand)
    (valid : target.Valid) (exposes : target.Exposes normal) :
    demand.Valid ∧ target.modes = demand.modes ∧
      ∀ tab, Applied.SlotTests tab target demand := by
  induction proposed generalizing target with
  | nil =>
    cases target <;> simp [TyArgs.Exposes] at exposes
    exact ⟨trivial,rfl,Applied.nil_holds⟩
  | @inv p d ps ds vp vd back next ih =>
    cases target <;> simp only [TyArgs.Exposes] at exposes
    all_goals try contradiction
    case inv l u tail =>
      obtain ⟨good,shape,tests⟩ := ih valid.2.2.2 exposes.2
      have eq := exposed_center_observations l p u d valid.2.2.1 back exposes.1
      refine ⟨⟨vp,vd,?_,good⟩,congrArg (List.cons Variance.invariant) shape,?_⟩
      · exact fun tab n q h => (eq tab n q).2.2.mpr h
      · intro tab
        apply (Applied.inv_iff tab l p u d tail ds).mpr
        refine ⟨?_,?_,tests tab⟩
        · intro c n q h
          exact (eq c n q).1.mpr ((eq c n q).2.2.mpr h)
        · intro c n q h
          exact (eq c n q).2.2.mpr ((eq c n q).2.1.mp h)

private theorem compared_invariant_agreement {actual roots : TyArgs Empty .producer}
    {low high : TyArgs Empty .demand} (bits : InvariantPoints actual low)
    (centres : InvariantCentres roots high) (ambient : CastTable)
    (shape : actual.modes = high.modes) (tests : Applied.SlotTests ambient actual high) :
    CentreAgreement actual low roots high := by
  induction bits generalizing roots high with
  | nil =>
    cases centres with
    | nil => exact .nil
    | inv _ _ _ rest => simp [TyArgs.modes] at shape
  | @inv l u ls us mirrored rest ih =>
    cases centres with
    | nil => simp [TyArgs.modes] at shape
    | @inv p d ps ds pv dv back next =>
      have related := (Ground.point_anchor_iff ambient l p u d mirrored back ls ds).mp tests
      exact .inv (fun t n q => (related.1 t n q).symm)
        (fun t n q => (related.2.1 t n q).symm) (ih next (List.cons.inj shape).2 related.2.2)

/-- Subsumption may change a scrutinee's written bounds before the
pattern opens it. If the source already carries invariant points, every
centre opened by the target has exactly the same observations as the
corresponding source point, at all cast tables and depths. -/
theorem invariant_exposure_rigid (family : Nat)
    {actual target normal : TyArgs Empty .producer}
    {sourceDemand openedDemand : TyArgs Empty .demand}
    (source : InvariantPoints actual sourceDemand)
    (opened : InvariantCentres normal openedDemand)
    (nonempty : openedDemand.modes ≠ [])
    (exposes : target.Exposes normal)
    (weak : Subtype (.tycon family actual) (.tycon family target)) :
    CentreAgreement actual sourceDemand normal openedDemand := by
  obtain ⟨valid,shape,rows⟩ := opened_spine_checks opened weak.2.1 exposes
  have checked := (Applied.accepts_iff CastTable.empty family family target openedDemand nonempty).mpr
    ⟨weak.2.1,valid,rfl,shape,rows CastTable.empty⟩
  have carried := weak.2.2 CastTable.empty (.tycon family openedDemand) checked
  obtain ⟨_,_,_,actualShape,actualRows⟩ :=
    (Applied.accepts_iff CastTable.empty family family actual openedDemand nonempty).mp carried
  exact compared_invariant_agreement source opened CastTable.empty actualShape actualRows

#print axioms invariant_exposure_rigid

end DeferredCase


private theorem lift_mono_payloads {α : Type} (fields : List α)
    (old new : α → MonoTy) (claim : ∀ a ∈ fields, Subtype (new a) (old a)) (ctx : List Binding) :
    ContextLift (fields.map (fun a => Binding.mono (old a)) ++ ctx)
      (fields.map (fun a => Binding.mono (new a)) ++ ctx) := by
  induction fields with
  | nil => exact lift_context_refl ctx
  | cons a rest ih =>
    exact .cons (.strengthen (claim a (List.Mem.head _)))
      (ih fun b mem => claim b (List.Mem.tail _ mem))

private theorem invariant_pointSpine (xs : List ClosedCaseTy) :
    DeferredCase.InvariantPoints (pointSpine .producer xs) (pointSpine .demand xs) := by
  induction xs with
  | nil => exact .nil
  | cons a tail ih => exact .inv (Ground.closed_annotation_mirrored a) ih

private theorem invariant_indexedSpine {n : Nat} (x : Assignment n) (coh : Coherent x)
    (indices : List (Fin n)) :
    DeferredCase.InvariantCentres (indexedSpine .producer x indices) (indexedSpine .demand x indices) := by
  induction indices with
  | nil => exact .nil
  | cons i tail ih =>
    obtain ⟨vd,vp,back⟩ := coh i
    exact .inv vp vd back ih

private theorem agreed_index {n : Nat} (x y : Assignment n) (indices : List (Fin n))
    (agree : DeferredCase.CentreAgreement (indexedSpine .producer x indices) (indexedSpine .demand x indices)
      (indexedSpine .producer y indices) (indexedSpine .demand y indices)) :
    ∀ j ∈ indices, ∀ p, DeferredCase.SameObservations (x p j) (y p j) := by
  induction indices with
  | nil => simp
  | cons i tail ih =>
    cases agree with
    | inv pr dm next =>
      intro j mem p
      rcases List.mem_cons.mp mem with eq | inTail
      · subst j
        cases p
        · exact pr
        · exact dm
      · exact ih next j inTail p

private theorem rigid_centre_agrees (known : RigidCase) (decl : EnumDecl) (same : decl.modes = known.modes)
    (input : MonoTy) (x : Assignment decl.modes.length) (coh : Coherent x)
    (opened : input.Exposes (((decl.result known.family).toTy .producer).subst x))
    (below : Subtype known.producer input) :
    ∀ p i, DeferredCase.SameObservations (known.assign decl same p i) (x p i) := by
  rw [result_indexedSpine known decl same] at opened
  cases input <;> try (exact False.elim opened.2)
  case tycon family args =>
    obtain ⟨_,shape,openedArgs⟩ := opened
    have sameFamily : family = known.family := shape
    subst family
    let indices := List.finRange decl.modes.length
    have nonempty : (indexedSpine .demand x indices).modes ≠ [] := by
      intro hz
      have len := congrArg List.length hz
      rw [indexedSpine_modes,List.length_replicate] at len
      have lenMode : indices.length = known.centres.length := by
        simp only [indices,List.finRange,List.length_ofFn,same,RigidCase.modes,List.length_replicate]
      have lenZero : known.centres.length = 0 := lenMode.symm.trans len
      exact known.someCentre (List.length_eq_zero_iff.mp lenZero)
    have corresponding := DeferredCase.invariant_exposure_rigid known.family
      (invariant_pointSpine known.centres) (invariant_indexedSpine x coh indices) nonempty openedArgs below
    have left (p : Polarity) :
        indexedSpine p (known.assign decl same) indices = pointSpine p known.centres := by
      rw [indexedSpine_points]
      exact congrArg (pointSpine p) (picked_points known decl same)
    rw [← left .producer,← left .demand] at corresponding
    exact fun p i => agreed_index _ _ indices corresponding i (List.mem_finRange i) p

private theorem invert_allowed_arm {env : Env} {plan : CasePlan} {pat : Pattern}
    {body : Expr} {input output : MonoTy} {last : List (Pattern × Expr)}
    {fields : List (AnnotationTy (Fin 0))}
    (allow : planPayload env plan pat = some fields)
    (inputComparison : PrincipalCaseInput plan input)
    (typed : ArmsTyping env.enums (env.locals.map Binding.signature) input ((pat,body)::last) output) :
    Typing (payloadEnv env fields) body output ∧
      ArmsTyping env.enums (env.locals.map Binding.signature) input last output := by
  cases plan with
  | ordinary head => exact invert_nominal_arm allow typed
  | invariant known =>
    cases typed
    case cons bind hd tail =>
      rename_i locals
      cases pat
      case wildcard =>
        have empty : fields = [] := Option.some.inj allow |>.symm
        have noLocals : locals = [] := bind
        subst fields
        rw [noLocals] at hd
        exact ⟨hd,tail⟩
      case bind => contradiction
      case ctor family tag arity =>
        obtain ⟨eqF,selected,de,same,templates,atTag,len,fieldsEq⟩ :=
          rigidFields_declaration env known family tag arity fields allow
        subst family
        obtain ⟨decl,haveDecl,args,haveTag,_,x,coh,exposed,localsEq,valid⟩ := bind
        rw [de] at haveDecl
        cases haveDecl
        rw [atTag] at haveTag
        cases haveTag
        have pointwise := rigid_centre_agrees known selected same input x coh exposed inputComparison
        let chosen := known.assign selected same
        have sub (a : AnnotationTy (Fin selected.modes.length)) (mem : a ∈ templates) :
            Subtype ((a.toTy .producer).subst chosen) ((a.toTy .producer).subst x) := by
          have obs := DeferredCase.subst_preserves_observation_agreement chosen x pointwise
            (a.toTy .producer)
          have member : ((a.toTy .producer).subst x) ∈ locals := by
            rw [localsEq]
            exact List.mem_map_of_mem mem
          have real := valid _ member
          have safe := (annotation_mirrored chosen (DeferredCase.atAnnotation_mirrored _) a).1
          exact ⟨safe,real,fun c q use => ⟨safe,use.2.1,fun n probe ask =>
            (obs c n probe).mpr (use.2.2 n probe ask)⟩⟩
        rw [localsEq,List.map_map] at hd
        have transfer := transport_context hd _ (lift_mono_payloads templates
          (fun a => (a.toTy .producer).subst x) (fun a => (a.toTy .producer).subst chosen) sub _)
        refine ⟨(typing_with_fixed_payloads env fields body output).mpr ?_,tail⟩
        have mapPayloads : (fields.map payloadType).map Binding.mono =
            fields.map (fun a => Binding.mono (payloadType a)) := by
          rw [List.map_map]
          rfl
        rw [← mapPayloads,fieldsEq,rigid_payload_list,List.map_map]
        exact transfer

private def PrincipalArms (env : Env) (arms : List (Pattern × Expr)) : Prop :=
  ∀ head s, inferArms env head arms = .ok s → ∀ input output,
      PrincipalCaseInput head input →
    ArmsTyping env.enums (env.locals.map Binding.signature) input arms output →
    ∃ inst, s.Instance inst ∧ Subtype inst output

private theorem principal_arm_cons (env : Env) (head : Pattern × Expr)
    (tail : List (Pattern × Expr)) (prior : ∀ env', ReturnPrincipal env' head.2)
    (more : PrincipalArms env tail) : PrincipalArms env (head :: tail) := by
  intro mode s got input output compare typed
  obtain ⟨pat,body⟩ := head
  cases allow : planPayload env mode pat with
  | none => simp [inferArms,allow] at got
  | some fields =>
    have ⟨bodyTyped,tailTyped⟩ := invert_allowed_arm allow compare typed
    cases bodyGot : infer (payloadEnv env fields) body with
    | error _ => simp [inferArms,allow,bodyGot] at got
    | ok first =>
      obtain ⟨u,instU,belowU⟩ := prior _ first bodyGot output bodyTyped
      cases tail with
      | nil =>
        have eq : first = s := by simpa [inferArms,allow,bodyGot] using got
        subst s
        exact ⟨u,instU,belowU⟩
      | cons hd tl =>
        rw [inferArms,allow] at got
        simp only [bodyGot] at got
        cases restGot : inferArms env mode (hd :: tl) with
        | error _ => rw [restGot] at got; contradiction
        | ok rest =>
          rw [restGot] at got
          have eq : DeferredCase.packet first rest = s := Except.ok.inj got
          subst s
          obtain ⟨v,instV,belowV⟩ := more mode rest restGot input output compare tailTyped
          exact ⟨_,(DeferredCase.packet_instance_iff _ _ _).mpr ⟨u,v,instU,instV,rfl⟩,
            (DeferredCase.subtype_union_iff _ _ _).mpr ⟨belowU,belowV⟩⟩

private def ScopedCoverage {n : Nat} (locals : List (Ty (Fin n) .producer)) (x : Assignment n) (e : Expr) :
    {p : Polarity} → Ty Empty p → Prop
  | p, t => ∀ raw (code : ScopedCode locals e raw), (∀ r ∈ code.rows, Centers.Holds x r) ∧
    (match p,t with
    | .producer,t => Subtype (raw.subst x) t
    | .demand,t => Accepts CastTable.empty (raw.subst x) t)

/-- The proof follows the declarative derivation through subsumption
and checking, while the emitted scope and constraints never change.
In particular a demand judgment for a field need not have been made
by inserting a final check rule. -/
private theorem scoped_cover {n : Nat} (locals : List (Ty (Fin n) .producer)) (x : Assignment n)
    (captured : List Binding) (localValid : ∀ t ∈ locals, (t.subst x).Valid)
    {enums : List EnumDecl} {ctx : List Binding} {e : Expr} {p : Polarity} {t : Ty Empty p}
    (typed : LocalTyping enums ctx e t) :
    ctx = scopedBindings locals x captured → ScopedCoverage locals x e t := by
  induction typed using LocalTyping.rec
    (motive_2 := fun _ {_} _ _ => True) (motive_3 := fun _ _ _ _ => True)
    (motive_4 := fun _ _ _ _ _ => True)
  all_goals try exact True.intro
  case var =>
    rename_i mode Γ idx b ty found binding unused
    intro ctxEq raw code
    cases code
    case read atSlot =>
      rw [ctxEq] at found
      have eq := Option.some.inj (found.symm.trans (scoped_lookup atSlot x captured))
      cases eq
      cases binding
      exact ⟨(fun _ no => False.elim (List.not_mem_nil no)),subRefl _ (localValid _ (List.mem_of_getElem? atSlot))⟩
  case lit =>
    rename_i ctx' value
    intro ctxEq raw code
    cases code
    refine ⟨(fun _ no => False.elim (List.not_mem_nil no)),?_⟩
    rw [scoped_literal_view]
    exact subRefl _ (literal_valid _)
  case app =>
    rename_i Γ funE argE input output funTyped argTyped ihF ihA
    intro ctxEq raw code
    cases code
    case call a f =>
      obtain ⟨funRows,sub⟩ := ihF ctxEq _ f
      obtain ⟨argRows,fit⟩ := ihA ctxEq _ a
      refine ⟨?_,arrow_result_transfer sub⟩
      intro row mem
      rcases List.mem_cons.mp mem with rfl | later
      · exact arrow_domain_transfer sub fit
      · exact (List.mem_append.mp later).elim (funRows row) (argRows row)
  case field =>
    rename_i mode Γ record label target codeRecord ih
    intro ctxEq raw code
    cases code
    case field theRecord found =>
      obtain ⟨rows,related⟩ := ih ctxEq _ theRecord
      refine ⟨rows,?_⟩
      have foundClosed := lookup_field_subst x _ _ _ found
      cases mode
      · exact subtype_field_result _ _ _ _ foundClosed related
      · exact accepts_field_result CastTable.empty _ _ _ _ foundClosed related
  case subsume sourceTyped below ih =>
    intro ctxEq raw code
    obtain ⟨rows,sub⟩ := ih ctxEq raw code
    exact ⟨rows,subTrans sub below⟩
  case check sourceTyped fit ih =>
    intro ctxEq raw code
    obtain ⟨rows,sub⟩ := ih ctxEq raw code
    exact ⟨rows,sub.2.2 _ _ fit⟩
  all_goals try (intro _ _ code; cases code)
  all_goals (intros; exact True.intro)

private theorem ScopedCode.result_le {n : Nat} {locals : List (Ty (Fin n) .producer)}
    {e : Expr} {ty : Ty (Fin n) .producer} (code : ScopedCode locals e ty)
    (enums : List EnumDecl) (x : Assignment n) (captured : List Binding)
    (localValid : ∀ t ∈ locals, (t.subst x).Valid) :
    ∀ target : MonoTy, LocalTyping enums (scopedBindings locals x captured) e target →
      (∀ r ∈ code.rows, Centers.Holds x r) ∧ Subtype (ty.subst x) target :=
  fun _ typed => scoped_cover locals x captured localValid typed rfl ty code


private theorem resolvedSlotSpine_pointwise {n : Nat} (x : Assignment n) (coh : Coherent x)
    (slots : List (SymbolicSlot n)) (valid : (resolvedSlotSpine .producer x slots).Valid) :
    DeferredCase.InvariantPoints (resolvedSlotSpine .producer x slots) (resolvedSlotSpine .demand x slots) := by
  induction slots with
  | nil => exact .nil
  | cons slot tail ih =>
    obtain ⟨vp,vd,forward,rest⟩ := valid
    exact .inv (slot.mirror_at x coh vp vd forward) (ih rest)

private theorem SymbolicScope.centres {env : Env} {s : Scheme}
    (sc : SymbolicScope env s) (original : Assignment s.parameters)
    (w : SourceWitness s original) (input : MonoTy) (target : Assignment sc.decl.modes.length)
    (coh : Coherent target) (opened : input.Exposes (((sc.decl.result sc.head.family).toTy .producer).subst target))
    (below : Subtype (s.body.subst original) input) :
    ∀ p i, DeferredCase.SameObservations (sc.head.assign sc.decl sc.modes original p i) (target p i) := by
  have all (i : Fin sc.decl.modes.length) : sc.decl.modes.get i = .invariant := by
    have member : sc.decl.modes.get i ∈ sc.head.modes :=
      Eq.mp (congrArg (fun modes => sc.decl.modes.get i ∈ modes) sc.modes) (sc.decl.modes.get_mem i)
    exact (List.mem_replicate.mp member).2
  rw [result_all_invariant sc.decl all] at opened
  rw [sc.head.src_view] at below
  cases input <;> try exact False.elim opened.2
  case tycon family args =>
    obtain ⟨_,shape,openSpine⟩ := opened
    have same : family = sc.head.family := shape
    subst family
    let indices := List.finRange sc.decl.modes.length
    have notEmpty : (indexedSpine .demand target indices).modes ≠ [] := by
      intro hz
      have len := congrArg List.length hz
      rw [indexedSpine_modes,List.length_replicate] at len
      have lenModes : indices.length = sc.head.slots.length := by
        simp only [indices,List.finRange,List.length_ofFn,sc.modes,SymbolicHead.modes,List.length_replicate]
      exact sc.head.nonempty (List.length_eq_zero_iff.mp (lenModes.symm.trans len))
    have samePoint := DeferredCase.invariant_exposure_rigid sc.head.family
      (resolvedSlotSpine_pointwise original w.1 sc.head.slots below.1)
      (invariant_indexedSpine target coh indices) notEmpty openSpine below
    have collapse (p : Polarity) :
        indexedSpine p (sc.head.assign sc.decl sc.modes original) indices =
          resolvedSlotSpine p original sc.head.slots := by
      rw [indexedSpine_resolved p original (sc.head.slot sc.decl sc.modes)]
      exact congrArg (resolvedSlotSpine p original) (finRange_slots sc.head sc.decl sc.modes)
    rw [← collapse .producer,← collapse .demand] at samePoint
    exact fun p i => agreed_index _ _ indices samePoint i (List.mem_finRange i) p

private theorem SymbolicArm.below {env : Env} {s : Scheme} {sc : SymbolicScope env s}
    {arm : Pattern × Expr} {rest : List (Pattern × Expr)} (br : SymbolicArm sc arm)
    (original : Assignment s.parameters) (w : SourceWitness s original) (input output : MonoTy)
    (below : Subtype (s.body.subst original) input)
    (typed : ArmsTyping env.enums (env.locals.map Binding.signature) input (arm :: rest) output) :
    (∀ r ∈ br.program.proof.rows, Centers.Holds original r) ∧ Subtype (br.body.subst original) output := by
  obtain ⟨p,e⟩ := arm
  obtain ⟨⟨locals,pattern⟩,program⟩ := br
  cases typed
  case cons bindings typedBody tail =>
    rename_i types
    apply program.proof.result_le env.enums original _ (pattern.locals_valid original w) output
    cases pattern with
    | wild =>
      change types = [] at bindings
      rw [bindings] at typedBody
      exact typedBody
    | whole =>
      change types = [input] at bindings
      rw [bindings,List.map_cons,List.map_nil,List.cons_append,List.nil_append] at typedBody
      exact transport_context typedBody _ (.cons (.strengthen below) (lift_context_refl _))
    | declared lookup =>
      rename_i tag templates
      obtain ⟨decl,hasDecl,fields,look,_,chosen,coh,opens,typesEq,wf⟩ := bindings
      rw [sc.declaration] at hasDecl
      cases hasDecl
      rw [lookup] at look
      cases look
      have agrees := sc.centres original w input chosen coh opens below
      have transfer (a : AnnotationTy (Fin sc.decl.modes.length)) (mem : a ∈ templates) :
          Subtype ((a.toTy .producer).subst (sc.head.assign sc.decl sc.modes original))
            ((a.toTy .producer).subst chosen) := by
        have seen : ((a.toTy .producer).subst chosen) ∈ types := by
          rw [typesEq]
          exact List.mem_map_of_mem mem
        have valid := wf _ seen
        have live := sc.payload_valid original w a
        have obs := DeferredCase.subst_preserves_observation_agreement
          (sc.head.assign sc.decl sc.modes original) chosen agrees (a.toTy .producer)
        exact ⟨live,valid,fun c _ request => ⟨live,request.2.1,
          fun n q wants => (obs c n q).mpr (request.2.2 n q wants)⟩⟩
      rw [typesEq,List.map_map] at typedBody
      have transported := transport_context typedBody _ (lift_mono_payloads templates
        (fun a => (a.toTy .producer).subst chosen)
        (fun a => (a.toTy .producer).subst (sc.head.assign sc.decl sc.modes original))
        transfer _)
      rw [sc.bindings_eq,List.map_map]
      exact transported


private theorem SymbolicArms.result_le {env : Env} {s : Scheme} {sc : SymbolicScope env s}
    {arms : List (Pattern × Expr)} (br : SymbolicArms sc arms)
    (original : Assignment s.parameters) (w : SourceWitness s original) (input output : MonoTy)
    (below : Subtype (s.body.subst original) input) (nonempty : arms ≠ [])
    (typed : ArmsTyping env.enums (env.locals.map Binding.signature) input arms output) :
    (∀ r ∈ br.rows, Centers.Holds original r) ∧ Subtype (br.body.subst original) output := by
  induction br with
  | nil => contradiction
  | cons hd tail ih =>
    have ⟨headRows,first⟩ := hd.below original w input output below typed
    cases tail with
    | nil =>
      refine ⟨?_,first⟩
      intro r mem
      exact headRows _ (List.mem_append.mp mem |>.elim id (fun impossible => False.elim (List.not_mem_nil impossible)))
    | cons next rest =>
      cases typed
      case cons _ _ remaining =>
        have ⟨tailRows,nextBelow⟩ := ih (by simp) remaining
        refine ⟨?_,(DeferredCase.subtype_union_iff _ _ _).mpr ⟨first,nextBelow⟩⟩
        intro r mem
        exact (List.mem_append.mp mem).elim (headRows r) (tailRows r)

private theorem SymbolicProjection.below_arm {env : Env} {s : Scheme} {arms : List (Pattern × Expr)}
    (pr : SymbolicProjection env s arms) (original : Assignment s.parameters)
    (w : SourceWitness s original) (input output : MonoTy)
    (below : Subtype (s.body.subst original) input)
    (typed : ArmsTyping env.enums (env.locals.map Binding.signature) input arms output) :
    (∀ r ∈ pr.branches.rows, Centers.Holds original r) ∧ Subtype (pr.payload original) output :=
  pr.branches.result_le original w input output below pr.nonempty typed


private theorem principal_case (env : Env) (source : Expr) (arms : List (Pattern × Expr))
    (sourcePrincipal : ReturnPrincipal env source) (armPrincipal : PrincipalArms env arms) :
    ReturnPrincipal env (.caseE source arms) := by
  intro s hs target ht
  cases got : infer env source with
  | error _ => simp [infer,got] at hs
  | ok sourcePacket =>
    cases symbolic : symbolicCase env sourcePacket arms with
    | some verdict =>
      cases verdict with
      | error why => simp [infer,got,symbolic] at hs
      | ok projected =>
        have packetEq : projected = s := by simpa [infer,got,symbolic] using hs
        subst s
        obtain ⟨pr,eq,_⟩ := symbolicCase_readback symbolic
        subst projected
        obtain ⟨input,output,original,typed,weak⟩ := invert_case ht source arms rfl
        obtain ⟨orig,origInst,sub⟩ := sourcePrincipal sourcePacket got input original
        obtain ⟨valid,x,coh,rows,returned⟩ := origInst
        have w : SourceWitness _ x := ⟨coh,(fun r mem => by cases r <;> exact rows _ mem),returned.symm ▸ valid⟩
        obtain ⟨extra,take⟩ := pr.below_arm x w input output (returned.symm ▸ sub) typed
        exact ⟨_,pr.emits_instance x w extra,weak.elim (fun eq => eq ▸ take) (subTrans take)⟩
    | none =>
      by_cases covered : casePlanCovered env (chooseCasePlan sourcePacket arms) arms = true
      · have ar : inferArms env (chooseCasePlan sourcePacket arms) arms = .ok s := by
          simpa [infer,got,symbolic,covered] using hs
        obtain ⟨input,output,original,typed,weak⟩ := invert_case ht source arms rfl
        obtain ⟨orig,origInst,sub⟩ := sourcePrincipal sourcePacket got input original
        have targetComparison := same_case_parameter origInst arms sub
        obtain ⟨inst,ok,below⟩ := armPrincipal _ s ar input output targetComparison typed
        rcases weak with rfl | weak
        · exact ⟨inst,ok,below⟩
        · exact ⟨inst,ok,subTrans below weak⟩
      · simp [infer,got,symbolic,covered] at hs

/-- The actual packet of every successful expression covers *every*
declarative target, also for open and nested applications. No
closedness, anchor, or choice of successful witness is a premise.
This is conditional on an actual success, not the frozen Principal
statement which also demands completeness. -/
theorem infer_return_principal (env : Env) (e : Expr) :
    ∀ s, infer env e = .ok s → ∀ target, Typing env e target →
      ∃ inst, s.Instance inst ∧ Subtype inst target := by
  change ReturnPrincipal env e
  suffices ∀ Δ, ReturnPrincipal Δ e from this env
  apply Expr.rec
    (motive_1 := fun x => ∀ Δ, ReturnPrincipal Δ x)
    (motive_2 := fun _ => True) (motive_3 := fun as => ∀ Δ, PrincipalArms Δ as)
    (motive_4 := fun _ => True) (motive_5 := fun a => ∀ Δ, ReturnPrincipal Δ a.2)
    (t := e)
  all_goals try (intros; exact True.intro)
  all_goals try (intros; exact principal_atom_return _ _ True.intro)
  case lam =>
    intro body _ Δ s returned target typed
    cases h : scopedWrittenLambdaIn Δ body with
    | none => simp [infer,h] at returned
    | some packet =>
      have same : packet = s := by simpa [infer,h] using returned
      subst s
      exact scopedWrittenLambdaIn_principal Δ body packet h target typed
  case letE =>
    intro rhs body _ ih Δ s result target typed
    cases selected : AliasTransport.withAlias Δ rhs with
    | none => simp [infer,selected] at result
    | some opened =>
      have got : infer opened body = .ok s := by simpa [infer,selected] using result
      exact ih opened s got target ((AliasTransport.withAlias_typing selected target).mp typed)
  case caseE =>
    intro source arms sr branch Δ
    exact principal_case Δ source arms (sr Δ) (branch Δ)
  case app =>
    intro fn arg ihF ihA Δ s returned target typed
    obtain ⟨input,output,ft,at_,small⟩ := invert_application typed fn arg rfl
    cases gotF : infer Δ fn with
    | error _ => simp [infer,gotF] at returned
    | ok f =>
      cases gotA : infer Δ arg with
      | error _ => simp [infer,gotF,gotA] at returned
      | ok a =>
        obtain ⟨fnTy,fInst,subF⟩ := ihF Δ f gotF _ ft
        cases bot : rawNever f with
        | true =>
          have eq : bottomScheme = s := by simpa [infer,gotF,gotA,bot] using returned
          subst s
          have valid : target.Valid := by
            rcases small with rfl | h
            · exact subF.2.1.2
            · exact h.2.1
          exact ⟨_,bot_instance,never_subtype _ valid⟩
        | false =>
          cases emitted : Application.emitForCall f a with
          | none => simp [infer,gotF,gotA,bot,emitted] at returned
          | some packet =>
            cases cert : checkCallPacket packet with
            | false => simp [infer,gotF,gotA,bot,emitted,cert] at returned
            | true =>
              have eq : packet = s := by simpa [infer,gotF,gotA,bot,emitted,cert] using returned
              subst s
              obtain ⟨argTy,argTyped,argReq⟩ := AliasTransport.infer_env_check at_
              obtain ⟨actual,aInst,subA⟩ := ihA Δ a gotA argTy argTyped
              obtain ⟨result,inst,below⟩ := Application.emitForCall_principal
                f a packet emitted fnTy actual input output fInst aInst subF
                (subA.2.2 CastTable.empty input argReq)
              exact ⟨result,inst,small.elim (fun h => h ▸ below) (subTrans below)⟩
  all_goals first
    | (intros; simp [ReturnPrincipal,infer,inferAtom]; done)
    | (intro head tail prior more Δ; exact principal_arm_cons Δ head tail prior (more Δ))
    | (intro p e ih; exact ih)
    | (intro _ _ s got; simp [inferArms] at got)

theorem infer_identity_exact (env : Env) (t : MonoTy) :
    infer env (.lam (.var 0)) = .ok IdentityLambda.idPacket ∧
    (Typing env (.lam (.var 0)) t ↔ ∃ u, IdentityLambda.idPacket.Instance u ∧ Subtype u t) :=
  ⟨rfl,IdentityLambda.identity_packet_exact env t⟩

/-- The direct rank-one alias uses the same inferred packet as its body
in the extended lexical environment, without making the copied value
monomorphic or changing a dependent constructor's quantified names. -/
theorem infer_alias_exact (env opened : Env) (rhs body : Expr)
    (h : AliasTransport.withAlias env rhs = some opened) :
    infer env (.letE rhs body) = infer opened body ∧
      ∀ t, Typing env (.letE rhs body) t ↔ Typing opened body t :=
  ⟨by simp [infer,h],AliasTransport.withAlias_typing h⟩

#print axioms infer_alias_exact
#print axioms AliasTransport.infer_env_check

#print axioms infer_identity_exact

/-- The unspecialized scheme for the written lambda fragment. None
means the body was not read, not that it has no declarative type. -/
def lambdaCandidate (body : Expr) : Option Scheme := writtenLambda body

/-- Every read lambda body has an inhabited scheme, and each
declarative target is exactly weak enough for an instance of that
same returned scheme. -/
theorem infer_writtenLambda_exact (env : Env) (body : Expr) (s : Scheme)
    (read : lambdaCandidate body = some s) (t : MonoTy) :
    infer env (.lam body) = .ok s ∧
    (Typing env (.lam body) t ↔ ∃ u, s.Instance u ∧ Subtype u t) := by
  change writtenLambda body = some s at read
  refine ⟨?_,⟨writtenLambda_principal env body s read t,?_⟩⟩
  · have selected : scopedWrittenLambdaIn env body = some s := by simp [scopedWrittenLambdaIn,writtenLambdaIn,read]
    simp [infer,selected]
  · rintro ⟨u,live,below⟩
    exact .subsume ((writtenLambda_sound env body s read).2.1 u live) below

theorem lambdaCandidate_written_value_recovers (tree : LambdaReads.Tree) :
    ∃ s, lambdaCandidate tree.expr = some s := by
  unfold lambdaCandidate writtenLambda
  split
  · exact ⟨_,rfl⟩
  · exact ⟨LambdaReads.packet tree,by simp [LambdaReads.otherPacket,LambdaReads.read_written tree]⟩

/-- The same written fragment, also reading a root outer variable
from this input environment rather than mistaking it for the binder. -/
def lambdaCandidateIn (env : Env) (body : Expr) : Option Scheme := scopedWrittenLambdaIn env body

theorem infer_lambdaCandidateIn_exact (env : Env) (body : Expr) (s : Scheme)
    (h : lambdaCandidateIn env body = some s) (t : MonoTy) :
    infer env (.lam body) = .ok s ∧
    (Typing env (.lam body) t ↔ ∃ u, s.Instance u ∧ Subtype u t) := by
  change scopedWrittenLambdaIn env body = some s at h
  refine ⟨by simp [infer,h],⟨scopedWrittenLambdaIn_principal env body s h t,?_⟩⟩
  rintro ⟨u,one,below⟩
  exact .subsume ((scopedWrittenLambdaIn_sound env body s h).2.1 u one) below

/-- Every finite spine of two or more binders that returns one of its
own parameters is recognized, without a depth limit. A contextual name
does not shadow the selected binder. -/
theorem infer_single_read_lambda_spine_exact (env : Env) (pre i : Nat)
    (inside : i < pre+2) (t : MonoTy) :
    infer env (LambdaTower.wrap (pre+2) (.var i)) = .ok (LambdaTower.packet (pre+2) i) ∧
    (Typing env (LambdaTower.wrap (pre+2) (.var i)) t ↔
      ∃ u, (LambdaTower.packet (pre+2) i).Instance u ∧ Subtype u t) := by
  have plain : writtenLambda (.lam (LambdaTower.wrap pre (.var i))) = none := rfl
  have outside : LambdaCapture.candidate env (.lam (LambdaTower.wrap pre (.var i))) = none := rfl
  have read := LambdaTower.readSpine_wrap (pre+1) i
  change LambdaTower.readSpine (.lam (LambdaTower.wrap pre (.var i))) = some (pre+1,i) at read
  have selected : lambdaCandidateIn env (.lam (LambdaTower.wrap pre (.var i))) =
      some (LambdaTower.packet (pre+2) i) := by
    change scopedWrittenLambdaIn env (.lam (LambdaTower.wrap pre (.var i))) = _
    simp [scopedWrittenLambdaIn,writtenLambdaIn,plain,outside,LambdaTower.candidate,read,inside]
  exact infer_lambdaCandidateIn_exact env _ _ selected t

#print axioms infer_single_read_lambda_spine_exact

/-- Every finite scope-indexed written value obtains an actual principal
result. A compatibility route may preserve the old result when the
same source was already accepted; it has the same exact property. -/
theorem infer_scopedLambda_exact (env : Env) (n : Nat) (b : ScopedLambda.Body (n+1) env.locals) :
    ∃ s, infer env (.lam (LambdaTower.wrap n b.expr)) = .ok s ∧
      ∀ t, Typing env (.lam (LambdaTower.wrap n b.expr)) t ↔ ∃ u, s.Instance u ∧ Subtype u t := by
  let body := LambdaTower.wrap n b.expr
  have read := ScopedLambda.candidate_reads_written n b
  cases former : writtenLambdaIn env body with
  | none =>
    have chosen : lambdaCandidateIn env body = some (ScopedLambda.pack b) := by
      change scopedWrittenLambdaIn env body = _
      simp [scopedWrittenLambdaIn,former,read,body]
    exact ⟨_,(infer_lambdaCandidateIn_exact env body _ chosen .int).1,
      fun t => (infer_lambdaCandidateIn_exact env body _ chosen t).2⟩
  | some old =>
    have chosen : lambdaCandidateIn env body = some old := by
      change scopedWrittenLambdaIn env body = _
      simp [scopedWrittenLambdaIn,former]
    exact ⟨old,(infer_lambdaCandidateIn_exact env body old chosen .int).1,
      fun t => (infer_lambdaCandidateIn_exact env body old chosen t).2⟩

#print axioms infer_scopedLambda_exact


#print axioms lambdaCandidateIn
#print axioms infer_lambdaCandidateIn_exact

/-- A finite projection chain from the latest binder emits a single shared
leaf name. Its exactness quantifies over every declarative target. The list
stores the outermost (last executed) projection first. -/
theorem infer_read_path_exact (env : Env) (key : Nat) (tail : List Nat) (target : MonoTy) :
    let body := LambdaReads.pathExpr (key::tail)
    let packet : Scheme := ⟨1,[],.arrow
      (LambdaReads.pathNeed (key::tail) (.param 0)) (.param 0)⟩
    infer env (.lam body) = .ok packet ∧
      (Typing env (.lam body) target ↔ ∃ u, packet.Instance u ∧ Subtype u target) := by
  let tree := LambdaReads.Tree.get key tail
  exact infer_writtenLambda_exact env tree.expr (LambdaReads.packet tree)
    (by
      change LambdaReads.otherPacket tree.expr = _
      simp [LambdaReads.otherPacket,LambdaReads.read_written tree]) target

#print axioms infer_read_path_exact

#print axioms lambdaCandidate
#print axioms infer_writtenLambda_exact

/-- The generated packet before checking nonemptiness. The configured
checker may be incomplete; an emitted candidate gives a way to state
that obligation separately from the correctness of generation. -/
def symbolicCaseCandidate (env : Env) (source : Scheme) (arms : List (Pattern × Expr)) : Option Scheme :=
  (readSymbolicProjection env source arms).map SymbolicProjection.packet

/-- On a generated symbolic case candidate, the original arm judgment
is exactly its instance relation followed by declarative weakening.
This does not assume that the public checker accepted the candidate. -/
theorem symbolicCaseCandidate_exact (env : Env) (source : Expr) (arms : List (Pattern × Expr))
    (scrutinee result : Scheme) (got : infer env source = .ok scrutinee)
    (emitted : symbolicCaseCandidate env scrutinee arms = some result)
    (target : MonoTy) :
    Typing env (.caseE source arms) target ↔ ∃ u, result.Instance u ∧ Subtype u target := by
  obtain ⟨pr,_,eq⟩ := Option.map_eq_some_iff.mp emitted
  subst result
  constructor
  · intro typed
    obtain ⟨input,output,original,branches,weak⟩ := invert_case typed source arms rfl
    obtain ⟨inst,live,below⟩ := infer_return_principal env source scrutinee got input original
    obtain ⟨valid,x,coh,rows,body⟩ := live
    have w : SourceWitness scrutinee x :=
      ⟨coh,(fun r mem => by cases r <;> exact rows _ mem),body.symm ▸ valid⟩
    obtain ⟨extra,belowArms⟩ := pr.below_arm x w input output (body.symm ▸ below) branches
    exact ⟨_,pr.emits_instance x w extra,weak.elim (fun h => h ▸ belowArms) (subTrans belowArms)⟩
  · rintro ⟨u,live,below⟩
    obtain ⟨x,w,extra,eq⟩ := pr.reads_instance live
    have sourceOK := (infer_sound env source scrutinee got).2 _ (source_instance_of_witness _ x w)
    exact .subsume (eq ▸ pr.sound source x w extra sourceOK) below

/-- A checker with a true answer is sufficient for any generated case
candidate. The previous theorem isolates the unanswered direction on
checker false: it is a finite-constraint satisfiability question. -/
theorem infer_symbolicCase_of_checked (env : Env) (source : Expr) (arms : List (Pattern × Expr))
    (scrutinee result : Scheme) (got : infer env source = .ok scrutinee)
    (emitted : symbolicCaseCandidate env scrutinee arms = some result)
    (yes : Ground.checkOpen result = true) :
    infer env (.caseE source arms) = .ok result := by
  obtain ⟨pr,read,eq⟩ := Option.map_eq_some_iff.mp emitted
  subst result
  have accepted := finalizeSymbolic_from_old pr yes
  simp [infer,got,symbolicCase,read,accepted]

#print axioms symbolicCaseCandidate_exact
#print axioms infer_symbolicCase_of_checked

/-- A computable read of the exact primitive fragment of a generated
case constraint packet. None is outside the fragment (or no arm packet
was generated), not rejection. -/
def symbolicCasePrimitiveDecision (env : Env) (source : Scheme) (arms : List (Pattern × Expr)) :
    Option Bool :=
  (readSymbolicProjection env source arms).bind primitiveProjectionCheck

/-- Within the explicitly recognized fragment, the returned decision
is exact for nonemptiness of the original, unspecialized packet. -/
theorem symbolicCasePrimitiveDecision_exact (env : Env) (source result : Scheme)
    (arms : List (Pattern × Expr)) (a : Bool)
    (emitted : symbolicCaseCandidate env source arms = some result)
    (decided : symbolicCasePrimitiveDecision env source arms = some a) :
    a = true ↔ ∃ t, result.Instance t := by
  obtain ⟨pr,read,eq⟩ := Option.map_eq_some_iff.mp emitted
  subst result
  have selected : primitiveProjectionCheck pr = some a := by
    simpa [symbolicCasePrimitiveDecision,read] using decided
  exact primitiveProjectionCheck_exact pr selected

/-- Whenever this fragment is recognized, the public entry returns
exactly the generated scheme if there is a typing, and cannot accept
the case when the finite decision was negative. -/
theorem infer_symbolicCasePrimitive_iff (env : Env) (source : Expr) (arms : List (Pattern × Expr))
    (scrutinee result : Scheme) (got : infer env source = .ok scrutinee)
    (emitted : symbolicCaseCandidate env scrutinee arms = some result)
    (a : Bool) (decided : symbolicCasePrimitiveDecision env scrutinee arms = some a) :
    (a = true ↔ infer env (.caseE source arms) = .ok result) ∧
    (a = true ↔ ∃ target, Typing env (.caseE source arms) target) := by
  have checked := symbolicCasePrimitiveDecision_exact env scrutinee result arms a emitted decided
  have withType : a = true ↔ ∃ target, Typing env (.caseE source arms) target := by
    constructor
    · intro yes
      obtain ⟨t,w⟩ := checked.mp yes
      exact ⟨t,(symbolicCaseCandidate_exact env source arms scrutinee result got emitted t).mpr
        ⟨t,w,subRefl t w.1⟩⟩
    · rintro ⟨t,typing⟩
      obtain ⟨u,inst,_⟩ :=
        (symbolicCaseCandidate_exact env source arms scrutinee result got emitted t).mp typing
      exact checked.mpr ⟨u,inst⟩
  refine ⟨⟨?_,?_⟩,withType⟩
  · intro yes
    obtain ⟨pr,read,eq⟩ := Option.map_eq_some_iff.mp emitted
    subst result
    have chosen : primitiveProjectionCheck pr = some true := by
      simpa [symbolicCasePrimitiveDecision,read,yes] using decided
    simp [infer,got,symbolicCase,read,finalizeSymbolic,chosen]
  · intro accept
    obtain ⟨⟨t,inst⟩,sound⟩ := infer_sound _ _ _ accept
    exact withType.mpr ⟨t,sound _ inst⟩

theorem infer_symbolicCasePrimitive_rejects (env : Env) (source : Expr) (arms : List (Pattern × Expr))
    (scrutinee result : Scheme) (got : infer env source = .ok scrutinee)
    (emitted : symbolicCaseCandidate env scrutinee arms = some result)
    (no : symbolicCasePrimitiveDecision env scrutinee arms = some false) :
    infer env (.caseE source arms) = .error .untypable ∧
    ∀ t, ¬ Typing env (.caseE source arms) t := by
  refine ⟨?_,?_⟩
  · obtain ⟨pr,read,eq⟩ := Option.map_eq_some_iff.mp emitted
    subst result
    have chosen : primitiveProjectionCheck pr = some false := by
      simpa [symbolicCasePrimitiveDecision,read] using no
    simp [infer,got,symbolicCase,read,finalizeSymbolic,chosen]
  · intro t w
    exact Bool.noConfusion ((infer_symbolicCasePrimitive_iff env source arms scrutinee result
      got emitted false no).2.mpr ⟨t,w⟩)

#print axioms symbolicCasePrimitiveDecision
#print axioms symbolicCasePrimitiveDecision_exact
#print axioms infer_symbolicCasePrimitive_iff
#print axioms infer_symbolicCasePrimitive_rejects


/-- On an actual generated open application packet, a recognized
decision is exact for the declarative call, not merely for a candidate
chosen by the proof. In the positive case the public entry keeps the
entire packet. -/
theorem infer_primitiveApplication_iff (env : Env) (fn arg : Expr) (f a r : Scheme)
    (gotF : infer env fn = .ok f) (gotA : infer env arg = .ok a)
    (notBottom : f.body ≠ .never) (emitted : Application.emitForCall f a = some r)
    (answer : Bool) (decided : primitiveSchemeDecision r = some answer) :
    (answer = true ↔ infer env (.app fn arg) = .ok r) ∧
    (answer = true ↔ ∃ target, Typing env (.app fn arg) target) := by
  have ordinary : rawNever f = false := by
    unfold rawNever
    split
    · rename_i same
      exact (notBottom same).elim
    · rfl
  have checks : checkCallPacket r = answer := by simp [checkCallPacket,decided]
  have runs : (answer = true ↔ infer env (.app fn arg) = .ok r) := by
    cases answer <;> simp [infer,gotF,gotA,ordinary,emitted,checks]
  have condition := primitiveSchemeDecision_exact r answer decided
  refine ⟨runs,⟨?_,?_⟩⟩
  · intro yes
    obtain ⟨t,inst⟩ := condition.mp yes
    exact ⟨t,Application.emitForCall_sound env fn arg f a r emitted
      (infer_sound _ _ _ gotF).2 (infer_sound _ _ _ gotA).2 t inst⟩
  · rintro ⟨t,typed⟩
    obtain ⟨inp,res,tf,ta,_⟩ := invert_application typed fn arg rfl
    obtain ⟨v,hv,accepts⟩ := AliasTransport.infer_env_check ta
    obtain ⟨fTy,fInst,belowF⟩ := infer_return_principal env fn f gotF _ tf
    obtain ⟨aTy,aInst,belowA⟩ := infer_return_principal env arg a gotA _ hv
    obtain ⟨result,rs,_⟩ := Application.emitForCall_principal f a r emitted
      fTy aTy inp res fInst aInst belowF (belowA.2.2 CastTable.empty inp accepts)
    exact condition.mpr ⟨result,rs⟩

#print axioms primitiveSchemeDecision
#print axioms primitiveSchemeDecision_exact
#print axioms infer_primitiveApplication_iff

/-- For the current runnable implementation the only missing
principal obligation is existence of a return on every typable
input. This equivalence does not assert either side unconditionally. -/
theorem infer_principal_iff_complete : Principal infer ↔ Complete infer := by
  constructor
  · intro principal env e t typed
    obtain ⟨s,_,got,_,_⟩ := principal env e t typed
    exact ⟨s,got⟩
  · intro complete env e t typed
    obtain ⟨s,got⟩ := complete env e t typed
    obtain ⟨inst,existsInst,below⟩ := infer_return_principal env e s got _ typed
    exact ⟨s,inst,got,existsInst,below⟩

#print axioms infer_return_principal
#print axioms infer_principal_iff_complete

namespace Application

private def ClosedCallable {n : Nat} (x : Assignment n) :
    {p : Polarity} → Ty (Fin n) p → Prop
  | .demand, _ => True
  | .producer, t =>
    Probe.holdsAt CastTable.empty 0 (t.subst x) (.call .never .trivial) →
      ∃ d r, callableView t = some (d,r)

private theorem closed_callable {n : Nat} (zero : n = 0) (x : Assignment n)
    {p : Polarity} (t : Ty (Fin n) p) : ClosedCallable x t := by
  apply Ty.rec
    (motive_1 := fun _ t => ClosedCallable x t)
    (motive_2 := fun _ _ => True) (motive_3 := fun _ _ => True) (t := t)
  all_goals try (intros; exact True.intro)
  case param =>
    intro _ i
    exact Fin.elim0 (i.cast zero)
  case union =>
    intro l r left right hit
    obtain ⟨hl,hr⟩ := Centers.union_observes.mp hit
    obtain ⟨dl,rl,vl⟩ := left hl
    obtain ⟨dr,rr,vr⟩ := right hr
    exact ⟨.inter dl dr,.union rl rr,by simp [callableView,vl,vr]⟩
  case arrow =>
    intro mode a b _ _
    cases mode
    · exact fun _ => ⟨a,b,rfl⟩
    · exact trivial
  case never =>
    intro mode
    cases mode
    · exact fun _ => ⟨.any,.never,rfl⟩
    · exact trivial
  case tycon =>
    intro mode family args _
    cases mode
    · cases args <;> simp [ClosedCallable,Ty.subst,TyArgs.subst,Probe.holdsAt,Probe.step]
    · exact trivial
  all_goals
    intro mode
    cases mode <;> intros <;> first
      | exact True.intro
      | simp [ClosedCallable,Ty.subst,Probe.holdsAt,Probe.step]

private theorem callable_from_subtype (f : Scheme) (closed : f.parameters = 0)
    (t : MonoTy) (d : Demand) (r : MonoTy) (inst : f.Instance t)
    (sub : Subtype t (.arrow d r)) :
    ∃ a b, callableView f.body = some (a,b) := by
  let query : Demand := .arrow .never .any
  have arrowRead : Accepts CastTable.empty (.arrow d r) query :=
    ⟨sub.2.1,⟨trivial,trivial⟩,
      Ground.arrow_backward d r .never .any (Ground.type_never _ _)
        (fun t => Ground.type_any t _) CastTable.empty⟩
  obtain ⟨_,x,_,_,body⟩ := inst
  have seen := sub.2.2 CastTable.empty query arrowRead
  apply closed_callable closed x f.body
  rw [body]
  exact seen.2.2 0 (.call .never .trivial) ⟨trivial,trivial⟩

private theorem emitForCall_exists (f a : Scheme)
    (can : ∃ d r, callableView f.body = some (d,r)) :
    ∃ s, emitForCall f a = some s := by
  obtain ⟨d,r,yes⟩ := can
  unfold emitForCall fromView
  split
  next dom result body =>
    simp [emit,body]
  next _ _ =>
    simp [yes,emit]

end Application

/-- Applications are complete when their two actual child packets
are closed. This includes closed callable unions returned by case;
the premise is not a requirement that the raw callee be an arrow or
that any argument comparison already succeeded. -/
theorem infer_closed_dispatch_complete (env : Env) (fn arg : Expr) (f a : Scheme)
    (gotF : infer env fn = .ok f) (gotA : infer env arg = .ok a)
    (closedF : f.parameters = 0) (closedA : a.parameters = 0)
    (target : MonoTy) (typed : Typing env (.app fn arg) target) :
    ∃ ret, infer env (.app fn arg) = .ok ret := by
  by_cases bot : rawNever f = true
  · exact ⟨bottomScheme,by simp [infer,gotF,gotA,bot]⟩
  obtain ⟨in_,out,hF,hA,_⟩ := invert_application typed fn arg rfl
  obtain ⟨v,hV,originalFit⟩ := AliasTransport.infer_env_check hA
  obtain ⟨ft,fi,subF⟩ := infer_return_principal env fn f gotF _ hF
  obtain ⟨at_,ai,subA⟩ := infer_return_principal env arg a gotA v hV
  obtain ⟨ret,emitted⟩ :=
    Application.emitForCall_exists f a (Application.callable_from_subtype f closedF ft in_ out fi subF)
  obtain ⟨res,inst,_⟩ := Application.emitForCall_principal f a ret emitted _ _ _ _ fi ai subF
    (subA.2.2 CastTable.empty in_ originalFit)
  have closedRet : ret.parameters = 0 := by
    obtain ⟨virtual,chosen,published⟩ := Option.bind_eq_some_iff.mp emitted
    obtain ⟨_,_,_,rfl⟩ := Application.fromView_description f virtual chosen
    simpa [closedF,closedA] using application_parameters _ a ret published
  have rows := application_dispatch_rows f a ret (safe_return env fn f gotF).2
    (safe_return env arg a gotA).2 emitted
  have live : checkCallPacket ret = true :=
    (checkCallPacket_ground ret closedRet (supported_demands rows)).mpr ⟨res,inst⟩
  exact ⟨ret,by simp [infer,gotF,gotA,bot,emitted,live]⟩

#print axioms infer_closed_dispatch_complete



namespace Ground

private def reachableUpper {n : Nat} (next : Fin n → List (Fin n))
    (upper : Fin n → List ClosedAnn) (i : Fin n) : List ClosedAnn :=
  let missing := remainder next (List.finRange n) [i]
  (List.finRange n).flatMap fun j => if hasName missing j then [] else upper j

private theorem member_reachable_upper {n : Nat} (next : Fin n → List (Fin n))
    (upper : Fin n → List ClosedAnn) (i : Fin n) (a : ClosedAnn) :
    a ∈ reachableUpper next upper i ↔ ∃ j, Reaches next i j ∧ a ∈ upper j := by
  change a ∈ (List.finRange n).flatMap (fun j =>
      if hasName (remainder next (List.finRange n) [i]) j then [] else upper j) ↔ _
  simp only [List.mem_flatMap,List.mem_finRange,true_and,hasName_iff]
  refine exists_congr fun j => ?_
  by_cases hit : j ∈ remainder next (List.finRange n) [i]
  · have no : ¬ Reaches next i j := fun h => (remainder_exact next i j).mpr h hit
    simp [hit,no]
  · have reached := (remainder_exact next i j).mp hit
    simp [hit,reached]

private theorem reachable_trans {n : Nat} {next : Fin n → List (Fin n)}
    {a b c : Fin n} (first : Reaches next a b) (second : Reaches next b c) :
    Reaches next a c := by
  induction second with
  | self => exact first
  | step _ edge ih => exact .step ih edge

/-- The exact constraint language of the bare-name phase. Each edge i→j
means the producer at i must guarantee the demand at j. There are
no type constructors on an edge or variables inside an endpoint. -/
def BareModel {n : Nat} (next : Fin n → List (Fin n))
    (upper : Fin n → List (AnnotationTy (Fin 0))) (lower : Fin n → List MonoTy)
    (x : Assignment n) : Prop :=
  Coherent x ∧
    (∀ i j, j ∈ next i → ∀ t, Guarantees t (x .producer i) (x .demand j)) ∧
    (∀ i a, a ∈ upper i → ∀ t, Guarantees t (x .producer i) (compiledNegative a)) ∧
    (∀ i b, b ∈ lower i → ∀ t, Guarantees t b (x .demand i))

/-- Finite shared-name constraints admit a complete lower-endpoint test
whenever their sets of reachable upper demands are representable by this
fuse. This includes cyclic graphs. No width, path depth, or number of
distinct upper endpoints is a theorem premise. Failure to *represent*
the join is not a proof of unsatisfiability. -/
theorem bare_network_iff {n : Nat} (next : Fin n → List (Fin n))
    (upper : Fin n → List (AnnotationTy (Fin 0))) (lower : Fin n → List MonoTy)
    (chosen : Fin n → AnnotationTy (Fin 0))
    (representable : ∀ i, jointlyRefineMany (reachableUpper next upper i) = some (chosen i)) :
    (∀ i b, b ∈ lower i → guarantees b (compiledNegative (chosen i)) = true) ↔
      ∃ x, BareModel next upper lower x := by
  have gather : ∀ i t p, Guarantees t p (compiledNegative (chosen i)) ↔
      ∀ a ∈ reachableUpper next upper i, Guarantees t p (compiledNegative a) :=
    fun i => jointlyRefineMany_guarantees _ _ (representable i)
  have mir (i) := closed_annotation_mirrored (chosen i)
  constructor
  · intro check
    let x : Assignment n := fun pol i => ((chosen i).toTy pol).subst (anyAssignment 0)
    refine ⟨x, (fun i => ⟨(mir i).2.1,(mir i).1,
      fun t n q h => ((mir i).2.2 t n q).mp h⟩),?_,?_,?_⟩
    · intro i j edge t
      apply (gather j t (x .producer i)).mpr
      intro a access
      obtain ⟨k,jk,mem⟩ := (member_reachable_upper next upper j a).mp access
      have ik := reachable_trans (Reaches.step Reaches.self edge) jk
      apply (gather i t (x .producer i)).mp
        (fun n q h => ((mir i).2.2 t n q).mpr h) a
      exact (member_reachable_upper next upper i a).mpr ⟨k,ik,mem⟩
    · intro i a member t
      exact (gather i t (x .producer i)).mp (fun n q h => ((mir i).2.2 t n q).mpr h)
        a ((member_reachable_upper next upper i a).mpr ⟨i,.self,member⟩)
    · intro i b member t
      exact (guarantees_all_iff _ _).mp (check i b member) t
  · rintro ⟨x,coh,edges,highs,lows⟩ i b member
    apply (guarantees_all_iff _ _).mpr
    intro t
    apply (gather i t b).mpr
    intro upperArt reach
    obtain ⟨j,ij,hj⟩ := (member_reachable_upper next upper i upperArt).mp reach
    have follow : ∀ k, Reaches next i k → Guarantees t (x .producer i) (x .producer k) := by
      intro k path
      induction path with
      | self => exact fun _ _ h => h
      | @step a c _ edge prev =>
        exact fun n q h => prev n q (edges a c edge t n q ((coh c).2.2 t n q h))
    intro n q need
    exact lows i b member t n q ((coh i).2.2 t n q
      (follow j ij n q (highs j upperArt hj t n q need)))

#print axioms jointlyRefineMany_guarantees
#print axioms bare_network_iff

end Ground

namespace Ground

private def CheckedTypeEdges {n : Nat} (fuel : Nat) (x : Assignment n) : Prop :=
  ∀ l r, AtEmpty (l.subst x) (r.subst x) → ∀ u v,
    (u,v) ∈ typeEdges fuel l r → AllTables (x .producer u) (x .demand v)

private def CheckedSlotEdges {n : Nat} (fuel : Nat) (x : Assignment n) : Prop :=
  ∀ l r, Applied.SlotTests CastTable.empty (l.subst x) (r.subst x) → ∀ u v,
    (u,v) ∈ slotEdges fuel l r → AllTables (x .producer u) (x .demand v)

private theorem typeEdges_step {n : Nat} (fuel : Nat) (x : Assignment n)
    (types : CheckedTypeEdges fuel x) (slots : CheckedSlotEdges fuel x) :
    CheckedTypeEdges (fuel+1) x := by
  intro l r fit u v found
  cases l <;> cases r <;> simp only [typeEdges,List.mem_nil_iff] at found
  all_goals try contradiction
  case param.param a b =>
    have eq : (u,v) = (a,b) := List.mem_singleton.mp found
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
    exact (closed_polar_all_iff _ _).mp fit
  case arrow.arrow a b c d =>
    have ⟨in_,out⟩ := arrow_forward (a.subst x) (b.subst x) (c.subst x) (d.subst x) fit
    exact (List.mem_append.mp found).elim (types c a in_ u v) (types b d out u v)
  case tycon.tycon f a g b =>
    obtain ⟨head,_,reads⟩ := types_applied_forward f g (a.subst x) (b.subst x) fit
    subst g
    simp only [beq_self_eq_true,ite_true] at found
    exact slots a b reads u v found
  all_goals first
    | (rename_i a b _; exact False.elim (by contradiction))
    | (apply (List.mem_append.mp found).elim <;> intro member <;>
        refine types _ _ ?_ _ _ member <;>
        first
          | exact ((type_union _ _ _ _).mp fit).1
          | exact ((type_union _ _ _ _).mp fit).2
          | exact ((type_inter _ _ _ _).mp fit).1
          | exact ((type_inter _ _ _ _).mp fit).2)

private theorem slotEdges_step {n : Nat} (fuel : Nat) (x : Assignment n)
    (types : CheckedTypeEdges fuel x) (slots : CheckedSlotEdges fuel x) :
    CheckedSlotEdges (fuel+1) x := by
  intro l r fit u v found
  cases l <;> cases r <;> simp only [slotEdges,List.mem_nil_iff] at found
  all_goals try contradiction
  case cov.cov a as b bs =>
    obtain ⟨head,tail⟩ := (Applied.cov_iff CastTable.empty (a.subst x) (b.subst x)
      (as.subst x) (bs.subst x)).mp fit
    exact (List.mem_append.mp found).elim (types a b head u v) (slots as bs tail u v)
  case contra.contra a as b bs =>
    obtain ⟨head,tail⟩ := (Applied.contra_empty_iff (a.subst x) (b.subst x)
      (as.subst x) (bs.subst x)).mp fit
    exact (List.mem_append.mp found).elim (types b a head u v) (slots as bs tail u v)
  case inv.inv a b as c d bs =>
    obtain ⟨up,down,tail⟩ := (Applied.inv_iff CastTable.empty (a.subst x) (c.subst x)
      (b.subst x) (d.subst x) (as.subst x) (bs.subst x)).mp fit
    rcases List.mem_append.mp found with both | rest
    · exact (List.mem_append.mp both).elim
        (types a d (up CastTable.empty) u v) (types c b (down CastTable.empty) u v)
    · exact slots as bs tail u v rest
  case unused.unused as bs =>
    exact slots as bs ((Applied.unused_iff CastTable.empty _ _).mp fit) u v found

private theorem checkedEdges {n : Nat} (fuel : Nat) (x : Assignment n) :
    CheckedTypeEdges fuel x ∧ CheckedSlotEdges fuel x := by
  induction fuel with
  | zero =>
    constructor <;> intro _ _ _ _ _ impossible <;> contradiction
  | succ k h =>
    exact ⟨typeEdges_step k x h.1 h.2,slotEdges_step k x h.1 h.2⟩

/-- Every signed edge read from the syntax survives the independent
closed observation judgment under any assignment satisfying the rows.
In particular, descent through two arrows reverses twice; an invariant
slot contributes two distinct crossed edges, never a one-way default. -/
theorem structural_edge_observations {n : Nat} (rows : List (Bound (Fin n)))
    (x : Assignment n) (good : ∀ r ∈ rows, Centers.Holds x r) (u v : Fin n)
    (edge : (u,v) ∈ structuralEdges rows) : AllTables (x .producer u) (x .demand v) := by
  obtain ⟨r,mem,read⟩ := List.mem_flatMap.mp edge
  have checked := good r mem
  cases r <;> try contradiction
  case accepts a b =>
    exact (checkedEdges (nodes a + nodes b + 1) x).1 a b checked.2.2 u v read

/-- The cached, deduplicated worklist carries exactly the reachable
requirements of structural rows. If an actual model satisfies those
rows, every such path transfers observations back to its source. -/
theorem structural_path_observations {n : Nat} (rows : List (Bound (Fin n)))
    (x : Assignment n) (coh : Coherent x) (good : ∀ r ∈ rows, Centers.Holds x r)
    (u v : Fin n)
    (seen : v ∉ remainder (cachedSuccessors (structuralEdges rows)) (List.finRange n) [u]) :
    ∀ t, Guarantees t (x .producer u) (x .producer v) := by
  have path := (remainder_exact (cachedSuccessors (structuralEdges rows)) u v).mp seen
  clear seen
  induction path with
  | self => exact fun _ _ _ h => h
  | @step a b _ near ih =>
    have edge : (a,b) ∈ structuralEdges rows := by
      have direct := (cachedSuccessors_exact (structuralEdges rows) a b).mp near
      obtain ⟨⟨i,j⟩,mem,found⟩ := List.mem_filterMap.mp direct
      change (if i = a then some j else none) = some b at found
      by_cases same : i = a
      · subst i
        have eq : j = b := by simpa using found
        subst j
        exact mem
      · simp [same] at found
    have real := structural_edge_observations rows x good a b edge
    intro t depth q need
    exact ih t depth q (real t depth q ((coh b).2.2 t depth q need))

#print axioms structural_path_observations

#print axioms structural_edge_observations

end Ground


namespace Ground

private theorem args_exposes_self : (args : TyArgs Empty .producer) → args.Exposes args
  | .nil => by rw [TyArgs.Exposes]; exact True.intro
  | .cov _ rest => by rw [TyArgs.Exposes]; exact ⟨rfl,args_exposes_self rest⟩
  | .contra _ rest => by rw [TyArgs.Exposes]; exact ⟨rfl,args_exposes_self rest⟩
  | .inv _ _ rest => by rw [TyArgs.Exposes]; exact ⟨.inl ⟨rfl,rfl⟩,args_exposes_self rest⟩
  | .unused rest => by rw [TyArgs.Exposes]; exact args_exposes_self rest
termination_by args => argsSize args
decreasing_by all_goals simp [argsSize] <;> omega

/-- A chosen annotation assignment makes both views of the constructor
result agree. Executable acceptance is therefore exactly the existence
of the declarative *weakening to that point*, before matching its
constructor. It is not a test of raw exposure and it does not search
the possible centres. -/
theorem case_point_widening (source : MonoTy) (decl : EnumDecl) (family : Nat)
    (centres : Fin decl.modes.length → AnnotationTy (Fin 0)) :
    let x := cachedAssignment centres
    let result := positive x (decl.result family)
    let query := negative x (decl.result family)
    (Subtype source result ↔ accepts source query = true) ∧ result.Exposes result := by
  let x := cachedAssignment centres
  have views (i : Fin decl.modes.length) : Mirrored (x .producer i) (x .demand i) := by
    obtain ⟨p,d⟩ := cached_views centres i
    change Mirrored ((cachedAssignment centres) .producer i) ((cachedAssignment centres) .demand i)
    rw [p,d]
    exact closed_annotation_mirrored (centres i)
  have both := annotation_mirrored x views (decl.result family)
  refine ⟨mirrored_subtype_iff _ _ _ both,?_⟩
  change (positive x (decl.result family)).Valid ∧ _
  refine ⟨both.1,?_⟩
  change family = family ∧
    (argView x .producer (List.ofFn fun i => (decl.modes.get i, AnnotationTy.param i))).Exposes
      (argView x .producer (List.ofFn fun i => (decl.modes.get i, AnnotationTy.param i)))
  exact ⟨rfl,args_exposes_self _⟩

#print axioms mirrored_subtype_iff
#print axioms case_point_widening

end Ground



namespace Compositional

private abbrev Rows {n : Nat} (x : Assignment n) (bounds : List (Bound (Fin n))) : Prop :=
  ∀ b ∈ bounds, Centers.Holds x b

private def via {n m : Nat} (embedding : Fin n → Fin m) (x : Assignment m) :
    Assignment n := fun p i => x p (embedding i)

private theorem instance_read (s : Scheme) {t : MonoTy} (w : s.Instance t) :
    ∃ x : Assignment s.parameters, Coherent x ∧ Rows x s.bounds ∧
      (s.body.subst x).Valid ∧ s.body.subst x = t := by
  obtain ⟨valid,x,coh,rows,e⟩ := w
  exact ⟨x,coh,(fun b mem => by cases b <;> exact rows _ mem), e.symm ▸ valid,e⟩

private theorem instance_write (s : Scheme) (x : Assignment s.parameters)
    (coh : Coherent x) (rows : Rows x s.bounds) (valid : (s.body.subst x).Valid) :
    s.Instance (s.body.subst x) :=
  ⟨valid,x,coh,(fun b mem => by cases b <;> exact rows _ mem),rfl⟩

private theorem via_coherent {n m : Nat} (embedding : Fin n → Fin m)
    (x : Assignment m) (h : Coherent x) : Coherent (via embedding x) := fun i => h (embedding i)

private theorem via_rows {n m : Nat} (embedding : Fin n → Fin m)
    (x : Assignment m) (r : List (Bound (Fin n))) :
    Rows x (r.map (Application.mapBound embedding)) ↔ Rows (via embedding x) r := by
  constructor
  · intro renamed b old
    exact (Application.holds_renamed embedding x b).mp (renamed _ (List.mem_map_of_mem old))
  · intro old b renamed
    obtain ⟨original,h,rfl⟩ := List.mem_map.mp renamed
    exact (Application.holds_renamed embedding x original).mpr (old _ h)

private theorem rows_append {n : Nat} (x : Assignment n) (a b : List (Bound (Fin n))) :
    Rows x (a++b) ↔ Rows x a ∧ Rows x b := by
  exact ⟨fun h => ⟨fun _ inA => h _ (List.mem_append_left _ inA),
    fun _ inB => h _ (List.mem_append_right _ inB)⟩,
    fun ⟨l,r⟩ _ h => (List.mem_append.mp h).elim (l _) (r _)⟩

private theorem rows_cons {n : Nat} (x : Assignment n) (r : Bound (Fin n))
    (rs : List (Bound (Fin n))) :
    Rows x (r::rs) ↔ Centers.Holds x r ∧ Rows x rs := by
  exact ⟨fun h => ⟨h _ (.head _),fun _ m => h _ (.tail _ m)⟩,
    fun ⟨l,n⟩ q h => (List.mem_cons.mp h).elim (fun eq => eq.symm ▸ l) (n q)⟩

private theorem compose_name {n m k : Nat} (left : Fin n → Fin m) (right : Fin m → Fin k)
    (x : Assignment k) : via left (via right x) = via (right ∘ left) x := rfl

private theorem joined_left {n m : Nat} (l : Assignment n) (r : Assignment m) :
    via (Application.left m) (LambdaReads.joined l r) = l := by
  funext p i
  exact LambdaReads.joined_left l r p i

private theorem joined_right {n m : Nat} (l : Assignment n) (r : Assignment m) :
    via (Application.right n) (LambdaReads.joined l r) = r := by
  funext p i
  exact LambdaReads.joined_right l r p i

/-- Unevaluated constructor of a call packet. It never inspects the shape
of the callee's returned producer type. Its two additional names stand
for the actual domain and result of the declarative call. -/
private def callNames (f a : Scheme) : Nat := f.parameters+a.parameters+2

private def callLeft (f a : Scheme) : Fin f.parameters → Fin (callNames f a) :=
  Application.left 2 ∘ Application.left a.parameters

private def callRight (f a : Scheme) : Fin a.parameters → Fin (callNames f a) :=
  Application.left 2 ∘ Application.right f.parameters

private def callDomain (f a : Scheme) : Fin (callNames f a) := Application.right (f.parameters+a.parameters) (0 : Fin 2)
private def callResult (f a : Scheme) : Fin (callNames f a) := Application.right (f.parameters+a.parameters) (1 : Fin 2)

private def call (f a : Scheme) : Scheme :=
  let l := callLeft f a
  let r := callRight f a
  let d := callDomain f a
  let b := callResult f a
  ⟨callNames f a,
    .subtype (Application.rename l f.body) (.arrow (.param d) (.param b)) ::
    .accepts (Application.rename r a.body) (.param d) ::
    f.bounds.map (Application.mapBound l) ++ a.bounds.map (Application.mapBound r),
    .param b⟩

private theorem positive_any (d : Demand) (c : CastTable) : Guarantees c d (.any : MonoTy) := by
  intro n q test
  cases n <;> cases q <;> first | exact Ground.trivial_probe .. | contradiction

private theorem negative_never (out : MonoTy) (c : CastTable) :
    Guarantees c (.never : Demand) out := by
  intro n q _
  cases n <;> cases q <;> trivial

private def callViews (dom : Demand) (out : MonoTy) : Assignment 2 :=
  fun p i =>
    if i = 0 then match p with | .producer => .any | .demand => dom
    else match p with | .producer => out | .demand => .never

private theorem callViews_coherent (dom : Demand) (out : MonoTy) (dv : dom.Valid) (ov : out.Valid) :
    Coherent (callViews dom out) := by
  intro i
  by_cases z : i = 0
  · subst i
    exact ⟨dv,trivial,positive_any dom⟩
  · simpa only [callViews,ite_eq_right z] using
      (show (Ty.never : Demand).Valid ∧ out.Valid ∧ (∀ c, Guarantees c (.never : Demand) out) from
        ⟨trivial,ov,negative_never out⟩)

private theorem call_read (f a : Scheme) (t : MonoTy) (inst : (call f a).Instance t) :
    ∃ (fn arg : MonoTy) (d : Demand), f.Instance fn ∧ a.Instance arg ∧
      Subtype fn (.arrow d t) ∧ Accepts CastTable.empty arg d := by
  obtain ⟨x,coh,rows,_,value⟩ := instance_read _ inst
  change Assignment (callNames f a) at x
  let l := callLeft f a
  let r := callRight f a
  let dom := x .demand (callDomain f a)
  let ret := x .producer (callResult f a)
  let fn := f.body.subst (via l x)
  let val := a.body.subst (via r x)
  have actual : ret = t := value
  change Rows x (.subtype (Application.rename l f.body) (.arrow (.param (callDomain f a)) (.param (callResult f a))) ::
    .accepts (Application.rename r a.body) (.param (callDomain f a)) ::
      f.bounds.map (Application.mapBound l) ++ a.bounds.map (Application.mapBound r)) at rows
  obtain ⟨subtype,rest⟩ := (rows_cons ..).mp rows
  obtain ⟨accepts,inherited⟩ := (rows_cons ..).mp rest
  have typedF : Subtype fn (.arrow dom ret) := by
    change Subtype ((Application.rename l f.body).subst x) (.arrow dom ret) at subtype
    rwa [Application.subst_rename] at subtype
  have typedA : Accepts CastTable.empty val dom := by
    change Accepts CastTable.empty ((Application.rename r a.body).subst x) dom at accepts
    rwa [Application.subst_rename] at accepts
  obtain ⟨leftRows,rightRows⟩ := (rows_append ..).mp inherited
  exact ⟨fn,val,dom,instance_write f _ (via_coherent l x coh) ((via_rows ..).mp leftRows) typedF.1,
    instance_write a _ (via_coherent r x coh) ((via_rows ..).mp rightRows) typedA.1,
    actual ▸ typedF,typedA⟩

private theorem call_write (f a : Scheme) (fn arg out : MonoTy) (d : Demand)
    (fp : f.Instance fn) (ap : a.Instance arg) (sub : Subtype fn (.arrow d out))
    (fit : Accepts CastTable.empty arg d) : (call f a).Instance out := by
  obtain ⟨lx,lc,lr,_,lv⟩ := instance_read f fp
  obtain ⟨rx,rc,rr,_,rv⟩ := instance_read a ap
  let e := callViews d out
  let x : Assignment (callNames f a) := LambdaReads.joined (LambdaReads.joined lx rx) e
  have rightInput : x .demand (callDomain f a) = d := by
    change LambdaReads.joined (LambdaReads.joined lx rx) e .demand
      (Application.right (f.parameters+a.parameters) (0 : Fin 2)) = d
    rw [LambdaReads.joined_right]
    rfl
  have rightOutput : x .producer (callResult f a) = out := by
    change LambdaReads.joined (LambdaReads.joined lx rx) e .producer
      (Application.right (f.parameters+a.parameters) (1 : Fin 2)) = out
    rw [LambdaReads.joined_right]
    rfl
  have fRead : via (callLeft f a) x = lx := by
    funext p i
    change LambdaReads.joined (LambdaReads.joined lx rx) e p
      (Application.left 2 (Application.left a.parameters i)) = lx p i
    rw [LambdaReads.joined_left,LambdaReads.joined_left]
  have aRead : via (callRight f a) x = rx := by
    funext p i
    change LambdaReads.joined (LambdaReads.joined lx rx) e p
      (Application.left 2 (Application.right f.parameters i)) = rx p i
    rw [LambdaReads.joined_left,LambdaReads.joined_right]
  have dx := callViews_coherent d out sub.2.1.1 sub.2.1.2
  have c : Coherent x := LambdaReads.joined_coherent _ _ (LambdaReads.joined_coherent lx rx lc rc) dx
  have rows : Rows x (call f a).bounds := by
    apply (rows_cons ..).mpr
    refine ⟨?_,(rows_cons ..).mpr ⟨?_,(rows_append ..).mpr ⟨?_,?_⟩⟩⟩
    · change Subtype ((Application.rename (callLeft f a) f.body).subst x)
        (.arrow (x .demand (callDomain f a)) (x .producer (callResult f a)))
      rw [Application.subst_rename,rightInput,rightOutput]
      change Subtype (f.body.subst (via (callLeft f a) x)) (.arrow d out)
      rw [fRead,lv]
      exact sub
    · change Accepts CastTable.empty ((Application.rename (callRight f a) a.body).subst x)
        (x .demand (callDomain f a))
      rw [Application.subst_rename,rightInput]
      change Accepts CastTable.empty (a.body.subst (via (callRight f a) x)) d
      rw [aRead,rv]
      exact fit
    · apply (via_rows ..).mpr
      rwa [fRead]
    · apply (via_rows ..).mpr
      rwa [aRead]
  have result : (call f a).body.subst x = out := rightOutput
  exact result ▸ instance_write (call f a) x c rows (result.symm ▸ sub.2.1.2)

private theorem call_exact (f a : Scheme) (out : MonoTy) :
    (call f a).Instance out ↔ ∃ (fn arg : MonoTy) (d : Demand),
      f.Instance fn ∧ a.Instance arg ∧ Subtype fn (.arrow d out) ∧ Accepts CastTable.empty arg d :=
  ⟨call_read f a out,fun ⟨p,q,d,fp,ap,sub,fit⟩ => call_write f a p q out d fp ap sub fit⟩

#print axioms call_exact

end Compositional


namespace Compositional

private def fieldName (s : Scheme) : Fin (s.parameters+1) := Application.right s.parameters (0 : Fin 1)

private def field (s : Scheme) (key : Nat) : Scheme :=
  let l := Application.left (n := s.parameters) 1
  let b := fieldName s
  ⟨s.parameters+1,.subtype (Application.rename l s.body) (.record (.cons key (.param b) .nil)) ::
    s.bounds.map (Application.mapBound l),.param b⟩

private def oneValue (out : MonoTy) : Assignment 1 :=
  fun p _ => match p with | .producer => out | .demand => .never

private theorem oneValue_coh (out : MonoTy) (valid : out.Valid) : Coherent (oneValue out) :=
  fun _ => ⟨trivial,valid,negative_never out⟩

private theorem field_read (source : Scheme) (key : Nat) (t : MonoTy)
    (inst : (field source key).Instance t) :
    ∃ orig, source.Instance orig ∧ Subtype orig (.record (.cons key t .nil)) := by
  have w := instance_read _ inst
  obtain ⟨x,coh,rows,_,returned⟩ := w
  change Assignment (source.parameters+1) at x
  let l := Application.left (n := source.parameters) 1
  let out := x .producer (fieldName source)
  let s := source.body.subst (via l x)
  have eq : out = t := returned
  change Rows x (.subtype (Application.rename l source.body) (.record (.cons key (.param (fieldName source)) .nil)) ::
    source.bounds.map (Application.mapBound l)) at rows
  obtain ⟨sub,inherited⟩ := (rows_cons ..).mp rows
  change Subtype ((Application.rename l source.body).subst x) (.record (.cons key out .nil)) at sub
  rw [Application.subst_rename] at sub
  exact ⟨s,instance_write source _ (via_coherent l x coh) ((via_rows ..).mp inherited) sub.1,
    eq ▸ sub⟩

private theorem field_write (source : Scheme) (key : Nat) (u t : MonoTy)
    (inst : source.Instance u) (fits : Subtype u (.record (.cons key t .nil))) :
    (field source key).Instance t := by
  obtain ⟨z,coh,old,_,eq⟩ := instance_read source inst
  let l := Application.left (n := source.parameters) 1
  let x : Assignment (source.parameters+1) := LambdaReads.joined z (oneValue t)
  have read : via l x = z := joined_left _ _
  have leaf : x .producer (fieldName source) = t := by
    unfold fieldName
    exact LambdaReads.joined_right _ _ _ _
  have tc := fits.2.1.1
  have c := LambdaReads.joined_coherent z (oneValue t) coh (oneValue_coh t tc)
  have rows : Rows x (field source key).bounds := by
    change Rows x (.subtype (Application.rename l source.body)
      (.record (.cons key (.param (fieldName source)) .nil)) :: source.bounds.map (Application.mapBound l))
    apply (rows_cons ..).mpr
    refine ⟨?_,(via_rows ..).mpr ?_⟩
    · change Subtype ((Application.rename l source.body).subst x)
        (.record (.cons key (x .producer (fieldName source)) .nil))
      rw [Application.subst_rename,leaf]
      change Subtype (source.body.subst (via l x)) (.record (.cons key t .nil))
      rw [read,eq]
      exact fits
    · rwa [read]
  have result : (field source key).body.subst x = t := leaf
  exact result ▸ instance_write (field source key) x c rows (result.symm ▸ tc)

private theorem field_exact (source : Scheme) (key : Nat) (t : MonoTy) :
    (field source key).Instance t ↔ ∃ orig, source.Instance orig ∧ Subtype orig (.record (.cons key t .nil)) :=
  ⟨field_read source key t,fun ⟨u,one,fits⟩ => field_write source key u t one fits⟩

/-- The emitted single-field subtype can be reduced without assuming a
record head in the source. In particular positive unions must supply this
field in both branches, and Never supplies it vacuously. The field type
itself still requires the full all-tables subtype. -/
theorem one_field_subtype_iff (source out : MonoTy) (key : Nat) :
    Subtype source (.record (.cons key out .nil)) ↔
      source.Valid ∧ ∃ v, LambdaReads.projected key source = some v ∧ Subtype v out := by
  constructor
  · intro sub
    exact ⟨sub.1,LambdaReads.projection_below key source out sub⟩
  · rintro ⟨valid,v,found,sub⟩
    have fromSource := AliasTransport.lift_read key source v valid sub.1 found
    have cov := (LambdaReads.FieldsBelow.cons (key := key) sub .nil).subtype
    exact subTrans fromSource cov

#print axioms one_field_subtype_iff
#print axioms field_exact

end Compositional


namespace Compositional

private structure FieldRows where
  names : Nat
  bounds : List (Bound (Fin names))
  fields : RecordTy (Fin names) .producer

private def finalRecord (r : FieldRows) : Scheme :=
  ⟨r.names,r.bounds,.record r.fields⟩

private def emptyFields : FieldRows := ⟨0,[],.nil⟩

private def addField (key : Nat) (head : Scheme) (tail : FieldRows) : FieldRows :=
  let l := Application.left (n := head.parameters) tail.names
  let r := Application.right (m := tail.names) head.parameters
  ⟨head.parameters+tail.names,head.bounds.map (Application.mapBound l) ++
    tail.bounds.map (Application.mapBound r),
    .cons key (Application.rename l head.body) (LambdaReads.renameFields r tail.fields)⟩

private def RecordInstance (r : FieldRows) (fs : RecordTy Empty .producer) : Prop :=
  (finalRecord r).Instance (.record fs)

private theorem read_record_value (r : FieldRows) (t : MonoTy)
    (inst : (finalRecord r).Instance t) :
    ∃ fs, RecordInstance r fs ∧ t = .record fs := by
  obtain ⟨x,coh,rows,v,e⟩ := instance_read (finalRecord r) inst
  exact ⟨r.fields.subst x,instance_write _ _ coh rows v,e.symm⟩

private theorem record_nil : RecordInstance emptyFields .nil := by
  change (⟨0,[],.record .nil⟩ : Scheme).Instance (.record .nil)
  refine ⟨trivial,(fun _ i => Fin.elim0 i),(fun i => Fin.elim0 i),?_,rfl⟩
  intro _ mem
  cases mem

private theorem record_cons_sound (key : Nat) (h : Scheme) (t : FieldRows)
    (xs : RecordTy Empty .producer) (inst : RecordInstance (addField key h t) xs) :
    ∃ v ys, h.Instance v ∧ RecordInstance t ys ∧ xs = .cons key v ys := by
  obtain ⟨x,coh,rows,valid,eq⟩ := instance_read _ inst
  change Assignment (h.parameters+t.names) at x
  let l := Application.left (n := h.parameters) t.names
  let r := Application.right (m := t.names) h.parameters
  let head := h.body.subst (via l x)
  let tail := t.fields.subst (via r x)
  have value : ((addField key h t).fields).subst x = .cons key head tail := by
    change RecordTy.cons key ((Application.rename l h.body).subst x)
      ((LambdaReads.renameFields r t.fields).subst x) = _
    simp only [Application.subst_rename,LambdaReads.subst_renameFields]
    rfl
  change (Ty.record ((addField key h t).fields.subst x)).Valid at valid
  change Ty.record ((addField key h t).fields.subst x) = .record xs at eq
  rw [value] at valid eq
  change Rows x (h.bounds.map (Application.mapBound l) ++ t.bounds.map (Application.mapBound r)) at rows
  obtain ⟨lhe,rhe⟩ := (rows_append ..).mp rows
  exact ⟨head,tail,instance_write _ _ (via_coherent l x coh) ((via_rows ..).mp lhe) valid.1,
    instance_write (finalRecord t) _ (via_coherent r x coh) ((via_rows ..).mp rhe) valid.2,
    (Ty.record.inj eq).symm⟩

private theorem record_cons_principal (key : Nat) (h : Scheme) (t : FieldRows)
    (v : MonoTy) (ys : RecordTy Empty .producer) (head : h.Instance v)
    (tail : RecordInstance t ys) : RecordInstance (addField key h t) (.cons key v ys) := by
  obtain ⟨l,lc,lr,lv,le⟩ := instance_read h head
  obtain ⟨r,rc,rr,rv,re⟩ := instance_read (finalRecord t) tail
  change Assignment t.names at r
  let x : Assignment (h.parameters+t.names) := LambdaReads.joined l r
  have rows : Rows x (finalRecord (addField key h t)).bounds := by
    change Rows x (h.bounds.map (Application.mapBound (Application.left t.names)) ++
      t.bounds.map (Application.mapBound (Application.right h.parameters)))
    apply (rows_append ..).mpr
    constructor
    · apply (via_rows ..).mpr
      rwa [joined_left]
    · apply (via_rows ..).mpr
      rwa [joined_right]
  have value : (finalRecord (addField key h t)).body.subst x = .record (.cons key v ys) := by
    change Ty.record (.cons key ((Application.rename (Application.left t.names) h.body).subst x)
      ((LambdaReads.renameFields (Application.right h.parameters) t.fields).subst x)) = _
    simp only [Application.subst_rename,LambdaReads.subst_renameFields]
    change Ty.record (.cons key (h.body.subst (via (Application.left t.names) x))
      (t.fields.subst (via (Application.right h.parameters) x))) = _
    rw [joined_left,joined_right,le]
    exact congrArg (fun fs => Ty.record (.cons key v fs)) (Ty.record.inj re)
  have tailEq : t.fields.subst r = ys := Ty.record.inj re
  change (t.fields.subst r).Valid at rv
  have valid : (Ty.record (.cons key v ys)).Valid := ⟨le ▸ lv,tailEq ▸ rv⟩
  change (finalRecord (addField key h t)).Instance (.record (.cons key v ys))
  rw [← value]
  exact instance_write (finalRecord (addField key h t)) x
    (LambdaReads.joined_coherent l r lc rc) rows (value.symm ▸ valid)

end Compositional


namespace Compositional

private def Exact (env : Env) (e : Expr) (s : Scheme) : Prop :=
  ∀ t, Typing env e t ↔ ∃ u, s.Instance u ∧ Subtype u t

private def FieldExact (env : Env) (fs : List (Nat × Expr)) (s : FieldRows) : Prop :=
  (∀ ys, RecordInstance s ys → FieldsTyping env.enums (env.locals.map Binding.signature) fs ys) ∧
  (∀ ys, FieldsTyping env.enums (env.locals.map Binding.signature) fs ys →
    ∃ zs, RecordInstance s zs ∧ LambdaReads.FieldsBelow zs ys)

private theorem instance_typing {env : Env} {e : Expr} {s : Scheme} (h : Exact env e s)
    (t : MonoTy) (w : s.Instance t) : Typing env e t :=
  (h t).mpr ⟨t,w,subRefl _ w.1⟩

private theorem exact_atom (env : Env) (e : Expr) (isAtom : Atomic e) (s : Scheme)
    (read : inferAtom env e = .ok s) : Exact env e s := by
  intro t
  constructor
  · intro typed
    obtain ⟨r,v,ran,one,lower⟩ := inferAtom_principal env e t isAtom typed
    cases Except.ok.inj (read.symm.trans ran)
    exact ⟨v,one,lower⟩
  · rintro ⟨u,one,below⟩
    exact .subsume ((inferAtom_sound env e s read).2 u one) below

private theorem exact_call (env : Env) (f a : Expr) (s r : Scheme)
    (hf : Exact env f s) (ha : Exact env a r) : Exact env (.app f a) (call s r) := by
  intro t
  constructor
  · intro typed
    obtain ⟨inp,out,fn,arg,after⟩ := invert_application typed f a rfl
    obtain ⟨v,source,fit⟩ := AliasTransport.infer_env_check arg
    obtain ⟨p,one,sub⟩ := (hf (.arrow inp out)).mp fn
    obtain ⟨q,also,small⟩ := (ha v).mp source
    have exactFit := small.2.2 CastTable.empty inp fit
    exact ⟨out,call_write s r p q out inp one also sub exactFit,
      after.elim (fun eq => eq ▸ subRefl out sub.2.1.2) id⟩
  · rintro ⟨u,w,below⟩
    obtain ⟨fn,arg,d,hf0,ha0,sub,fit⟩ := call_read s r u w
    exact .subsume (.app (.subsume (instance_typing hf fn hf0) sub)
      (.check (instance_typing ha arg ha0) fit)) below

private theorem exact_field (env : Env) (e : Expr) (s : Scheme) (key : Nat)
    (source : Exact env e s) : Exact env (.field e key) (field s key) := by
  intro t
  constructor
  · intro typed
    obtain ⟨part,read,after⟩ := LambdaReads.projection_base typed e key rfl
    obtain ⟨u,inst,below⟩ := (source (.record (.cons key part .nil))).mp read
    exact ⟨part,field_write s key u part inst below,
      after.elim (fun eq => eq ▸ subRefl part below.2.1.1) id⟩
  · rintro ⟨u,inst,below⟩
    obtain ⟨orig,original,sub⟩ := field_read s key u inst
    exact .subsume (.field (.subsume (instance_typing source orig original) sub)) below

private theorem exact_record (env : Env) (es : List (Nat × Expr))
    (r : FieldRows) (fit : FieldExact env es r) : Exact env (.record es) (finalRecord r) := by
  intro t
  constructor
  · intro typed
    obtain ⟨raw,read,after⟩ := LambdaReads.record_base typed es rfl
    obtain ⟨out,inst,fields⟩ := fit.2 raw read
    have below := fields.subtype
    exact ⟨.record out,inst,after.elim (fun eq => eq ▸ below) (subTrans below)⟩
  · rintro ⟨u,inst,below⟩
    obtain ⟨fs,one,rfl⟩ := read_record_value r u inst
    exact .subsume (.record (fit.1 fs one)) below

private theorem exact_emptyFields (env : Env) : FieldExact env [] emptyFields := by
  constructor
  · intro ys inst
    obtain ⟨_,_,_,_,eq⟩ := instance_read _ inst
    have nilEq : RecordTy.nil = ys := Ty.record.inj eq
    cases nilEq
    exact .nil
  · intro ys typed
    cases typed
    exact ⟨.nil,record_nil,.nil⟩

private theorem exact_addField (env : Env) (key : Nat) (expr : Expr)
    (fields : List (Nat × Expr)) (h : Scheme) (f : FieldRows)
    (head : Exact env expr h) (tail : FieldExact env fields f) :
    FieldExact env ((key,expr)::fields) (addField key h f) := by
  constructor
  · intro fs inst
    obtain ⟨v,vs,hi,ti,rfl⟩ := record_cons_sound key h f fs inst
    exact .cons (instance_typing head v hi) (tail.1 vs ti)
  · intro ys typing
    cases typing with
    | cons hTyping tTyping =>
      obtain ⟨u,w,less⟩ := (head _).mp hTyping
      obtain ⟨vs,ti,rest⟩ := tail.2 _ tTyping
      exact ⟨.cons key u vs,record_cons_principal key h f u vs w ti,.cons less rest⟩

private theorem option_of_except {α β : Type} (q : Except α β) (s : β)
    (h : q.toOption = some s) : q = .ok s := by
  cases q
  case error => contradiction
  case ok v => exact congrArg Except.ok (Option.some.inj h)

mutual
  /-- One producer-packet emitter. Application and projection emit semantic
rows without consulting type head shapes or the solver. A missing packet
does not constitute a proof of untypability. -/
  def emitExpr (env : Env) : Expr → Option Scheme
    | .app f a => do
      let s ← emitExpr env f
      let r ← emitExpr env a
      pure (call s r)
    | .field src key => (emitExpr env src).map fun s => field s key
    | .record es => (emitFields env es).map finalRecord
    | .lam body => lambdaCandidateIn env body
    | .letE rhs body => (AliasTransport.withAlias env rhs).bind fun opened => emitExpr opened body
    | .caseE .. => none
    | atom => (inferAtom env atom).toOption
  termination_by structural e => e

  private def emitFields (env : Env) : List (Nat × Expr) → Option FieldRows
    | [] => some emptyFields
    | (key,e)::tail => do
      let head ← emitExpr env e
      let rest ← emitFields env tail
      pure (addField key head rest)
  termination_by structural es => es
end

mutual
  theorem emitExpr_exact (env : Env) (e : Expr) (s : Scheme)
      (read : emitExpr env e = some s) : Exact env e s := by
    cases e
    case app f a =>
      obtain ⟨p,fs,more⟩ := Option.bind_eq_some_iff.mp read
      obtain ⟨r,ar,both⟩ := Option.bind_eq_some_iff.mp more
      cases Option.some.inj both
      exact exact_call env f a p r (emitExpr_exact env f p fs) (emitExpr_exact env a r ar)
    case field src key =>
      obtain ⟨r,got,rfl⟩ := Option.map_eq_some_iff.mp read
      exact exact_field env src r key (emitExpr_exact env src r got)
    case record es =>
      obtain ⟨rows,got,rfl⟩ := Option.map_eq_some_iff.mp read
      exact exact_record env es rows (emitFields_exact env es rows got)
    case lam b =>
      intro t
      exact (infer_lambdaCandidateIn_exact env b s read t).2
    case letE rhs body =>
      obtain ⟨opened,alias,rest⟩ := Option.bind_eq_some_iff.mp read
      intro t
      exact (AliasTransport.withAlias_typing alias t).trans
        (emitExpr_exact opened body s rest t)
    case caseE => contradiction
    all_goals
      apply exact_atom env _ (by exact True.intro) s
      exact option_of_except _ _ read
  termination_by structural e

  private theorem emitFields_exact (env : Env) (es : List (Nat × Expr)) (r : FieldRows)
      (read : emitFields env es = some r) : FieldExact env es r := by
    cases es with
    | nil =>
      cases Option.some.inj read
      exact exact_emptyFields env
    | cons pair tail =>
      obtain ⟨key,e⟩ := pair
      obtain ⟨h,got,more⟩ := Option.bind_eq_some_iff.mp read
      obtain ⟨t,prior,shape⟩ := Option.bind_eq_some_iff.mp more
      cases Option.some.inj shape
      exact exact_addField env key e tail h t (emitExpr_exact env e h got)
        (emitFields_exact env tail t prior)
  termination_by structural es
end

#print axioms emitExpr
#print axioms emitExpr_exact

end Compositional


namespace Compositional

mutual
  /-- Fragment with no local environment extension. Applications, fields
  and record children can nest in any order and at any finite depth. -/
  inductive UnboundProducerSyntax : Expr → Prop where
    | atom {e : Expr} : Atomic e → UnboundProducerSyntax e
    | app {f a : Expr} : UnboundProducerSyntax f → UnboundProducerSyntax a →
        UnboundProducerSyntax (.app f a)
    | field {source : Expr} (key : Nat) : UnboundProducerSyntax source →
        UnboundProducerSyntax (.field source key)
    | record {fields : List (Nat × Expr)} : UnboundFieldSyntax fields →
        UnboundProducerSyntax (.record fields)

  inductive UnboundFieldSyntax : List (Nat × Expr) → Prop where
    | nil : UnboundFieldSyntax []
    | cons {e : Expr} {tail : List (Nat × Expr)} (key : Nat) :
        UnboundProducerSyntax e → UnboundFieldSyntax tail →
        UnboundFieldSyntax ((key,e)::tail)
end

private theorem read_atom (env : Env) (e : Expr) (shape : Atomic e)
    (s : Scheme) (go : inferAtom env e = .ok s) :
    emitExpr env e = some s := by
  cases e <;> first | exact congrArg Except.toOption go | cases shape

/-- No solvability/shape decision on the output is required to conclude
emission. Existence of a declarative typing suffices throughout the
whole displayed unbound grammar. -/
theorem emit_unbound_covers (env : Env) (e : Expr) (shape : UnboundProducerSyntax e) :
    ∀ t, Typing env e t → ∃ s, emitExpr env e = some s := by
  induction shape using UnboundProducerSyntax.rec
    (motive_2 := fun fs _ => ∀ raw,
      FieldsTyping env.enums (env.locals.map Binding.signature) fs raw →
        ∃ r, emitFields env fs = some r)
  case atom e isAtom =>
    intro t typed
    obtain ⟨s,_,got,_,_⟩ := inferAtom_principal env e t isAtom typed
    exact ⟨s,read_atom env _ isAtom _ got⟩
  case app fn arg _ _ fIH aIH =>
    intro t typed
    obtain ⟨d,o,fnTyped,argTyped,_⟩ := invert_application typed fn arg rfl
    obtain ⟨q,v,_⟩ := AliasTransport.infer_env_check argTyped
    obtain ⟨f,fp⟩ := fIH (.arrow d o) fnTyped
    obtain ⟨a,ap⟩ := aIH q v
    exact ⟨call f a,by simp [emitExpr,fp,ap]⟩
  case field src key _ ih =>
    intro t typed
    obtain ⟨out,read,_⟩ := LambdaReads.projection_base typed src key rfl
    obtain ⟨r,yes⟩ := ih (.record (.cons key out .nil)) read
    exact ⟨field r key,by simp [emitExpr,yes]⟩
  case record es _ ih =>
    intro t typed
    obtain ⟨raw,read,_⟩ := LambdaReads.record_base typed es rfl
    obtain ⟨r,yes⟩ := ih raw read
    exact ⟨finalRecord r,by simp [emitExpr,yes]⟩
  case nil =>
    intros
    exact ⟨emptyFields,rfl⟩
  case cons e tail key _ _ hIH tIH raw typed =>
    cases typed with
    | cons head rest =>
      obtain ⟨a,x⟩ := hIH _ head
      obtain ⟨b,y⟩ := tIH _ rest
      exact ⟨addField key a b,by simp [emitFields,x,y]⟩

theorem emit_unbound_principal (env : Env) (e : Expr)
    (inGrammar : UnboundProducerSyntax e) (t : MonoTy) (typed : Typing env e t) :
    ∃ s, emitExpr env e = some s ∧ ∃ p, s.Instance p ∧ Subtype p t := by
  obtain ⟨s,emitted⟩ := emit_unbound_covers env e inGrammar t typed
  exact ⟨s,emitted,(emitExpr_exact env e s emitted t).mp typed⟩

#print axioms emit_unbound_covers
#print axioms emit_unbound_principal

end Compositional


namespace Compositional

/-- A demand on any projection path can be emitted as one nested record
requirement at the lexical root. Its proof does not introduce a positive
proxy for a checked variable. -/
theorem parameter_path_check_sound {E : List EnumDecl} {Γ : List Binding}
    (j : Nat) (path : List Nat) (d wish : Demand) (read : Γ[j]? = some (.parameter d))
    (wv : wish.Valid)
    (all : ∀ c, Guarantees c d (LambdaReads.pathNeed path wish)) :
    LocalTyping E Γ (ScopedLambda.access j path) wish := by
  induction path generalizing wish with
  | nil => exact .var read (.parameter wv all)
  | cons key rest ih =>
    exact .field (ih (.record (.cons key wish .nil)) ⟨wv,trivial⟩ all)

private def PathCheckLower (_E : List EnumDecl) (Γ : List Binding) (e : Expr)
    {p : Polarity} (u : Ty Empty p) : Prop :=
  match p with
  | .producer => True
  | .demand =>
    ∀ (index : Nat) (path : List Nat) (input : Demand),
      e = ScopedLambda.access index path →
      Γ[index]? = some (.parameter input) → input.Valid →
      Guarantees CastTable.empty input (LambdaReads.pathNeed path u)

private theorem no_path_check {E : List EnumDecl} {Γ : List Binding} {e : Expr}
    {p : Polarity} {u : Ty Empty p}
    (awayVar : ∀ i, e ≠ .var i) (awayField : ∀ f key, e ≠ .field f key) :
    PathCheckLower E Γ e u := by
  cases p
  · trivial
  · intro i path d which
    cases path with
    | nil => exact (awayVar i which).elim
    | cons k tail => exact (awayField (ScopedLambda.access i tail) k which).elim

/-- For principality, the needed demand is reconstructed in the empty
cast table. This is exactly the table used for contravariance of the
eventual lambda input. Soundness checks the rebuilt input in all tables. -/
theorem parameter_path_check_principal {E : List EnumDecl} {Γ : List Binding} {e : Expr}
    {p : Polarity} {u : Ty Empty p} (typed : LocalTyping E Γ e u) :
    PathCheckLower E Γ e u := by
  induction typed using LocalTyping.rec
    (motive_2 := fun _ {_} _ _ => True)
    (motive_3 := fun _ _ _ _ => True) (motive_4 := fun _ _ _ _ _ => True)
  all_goals try (intros; exact True.intro)
  case var p Γ j b ty stored bound _ =>
    cases p
    · trivial
    · intro i path input which lookup valid
      cases path with
      | nil =>
        have n : j = i := Expr.var.inj which
        subst i
        have same : b = .parameter input := Option.some.inj (stored.symm.trans lookup)
        subst b
        cases bound with
        | parameter _ seen => exact seen CastTable.empty
      | cons _ _ => contradiction
  case field p Γ src key out before ih =>
    cases p
    · trivial
    · intro i path input which lookup valid
      cases path with
      | nil => contradiction
      | cons k tail =>
        change Expr.field src key = Expr.field (ScopedLambda.access i tail) k at which
        obtain ⟨form,same⟩ := Expr.field.inj which
        subst k
        exact ih i tail input form lookup valid
  case check Γ expr raw wish previous fit noIH =>
    intro i path input which lookup valid
    rw [which] at previous
    obtain ⟨negative,positive,nv,coh,read,below⟩ :=
      ScopedLambda.access_principal i path valid lookup raw previous
    have arg := below.2.2 CastTable.empty wish fit
    have stronger : Guarantees CastTable.empty negative wish :=
      fun n q h => coh CastTable.empty n q (arg.2.2 n q h)
    exact fun n q seen => read CastTable.empty n q
      (LambdaReads.pathNeed_guarantees path CastTable.empty stronger n q seen)
  all_goals
    apply no_path_check
    · intro z h
      cases h
    · intro f k h
      cases h

#print axioms parameter_path_check_sound
#print axioms parameter_path_check_principal

end Compositional


namespace Compositional

private abbrev emptyTable := CastTable.empty

/-- At depth zero, a positive type that has both primitive observations
also has the unrelated Unit observation. Positive unions require both
branches to expose every observation; they do not form intersections. -/
private def TwoPrimitive {p : Polarity} (t : Ty Empty p) : Prop :=
  match p with
  | .demand => True
  | .producer =>
    Probe.holdsAt emptyTable 0 t .int → Probe.holdsAt emptyTable 0 t .bool →
      Probe.holdsAt emptyTable 0 t .unit

private theorem producer_two_primitive {p : Polarity} (t : Ty Empty p) : TwoPrimitive t := by
  induction t using Ty.rec (motive_2 := fun _ _ => True) (motive_3 := fun _ _ => True)
  all_goals try exact True.intro
  case union a b ha hb =>
    intro ints bools
    have i := Centers.union_observes.mp ints
    have j := Centers.union_observes.mp bools
    exact Centers.union_observes.mpr ⟨ha i.1 j.1,hb i.2 j.2⟩
  case never =>
    rename_i mode
    cases mode
    · intro _ _; exact True.intro
    · trivial
  case param => rename_i _ h; exact Empty.elim h
  case tycon mode family args _ =>
    cases mode
    · cases args <;> first
      | (intro h; change (Head.nominal family = Head.int ∨ False) at h; cases h <;> contradiction)
      | (intro h; contradiction)
    · trivial
  case bool =>
    rename_i mode
    cases mode
    · intro h
      change (Head.bool = Head.int ∨ False) at h
      cases h <;> contradiction
    · trivial
  case int =>
    rename_i mode
    cases mode
    · intro _ h
      change (Head.int = Head.bool ∨ False) at h
      cases h <;> contradiction
    · trivial
  case unit =>
    rename_i mode
    cases mode
    · intro h
      change (Head.unit = Head.int ∨ False) at h
      cases h <;> contradiction
    · trivial
  case arrow mode _ _ _ _ => cases mode <;> first | trivial | intro h; contradiction
  case record mode _ _ => cases mode <;> first | trivial | intro h; contradiction
  all_goals (rename_i mode; cases mode <;> first | trivial | intro h; contradiction)

private def bothHeads : Demand := .inter .int .bool

/-- A real v2 demand derivation cannot in general be replaced by a
producer derivation plus an empty-table check. This is an internal
emission obligation, not a refutation of the frozen public theorem:
public Env contains signatures, whereas a lambda body contains parameters. -/
theorem parameter_demand_needs_its_own_emission (E : List EnumDecl) :
    LocalTyping E [.parameter bothHeads] (.var 0) bothHeads ∧
      ¬ ∃ t : MonoTy, LocalTyping E [.parameter bothHeads] (.var 0) t ∧
        Accepts CastTable.empty t bothHeads := by
  refine ⟨.var rfl (.parameter ⟨trivial,trivial⟩ (fun _ _ _ h => h)),?_⟩
  rintro ⟨t,typed,fit⟩
  obtain ⟨b,observed,below⟩ := LambdaTower.parameter_read typed 0 bothHeads rfl rfl
  have passed := below.2.2 CastTable.empty bothHeads fit
  have wantsInt : Probe.holdsAt emptyTable 0 bothHeads .int :=
    Centers.inter_observes.mpr (.inl (.inl rfl))
  have wantsBool : Probe.holdsAt emptyTable 0 bothHeads .bool :=
    Centers.inter_observes.mpr (.inr (.inl rfl))
  have unitSeen := producer_two_primitive b (passed.2.2 0 .int wantsInt) (passed.2.2 0 .bool wantsBool)
  have impossible := observed CastTable.empty 0 .unit unitSeen
  have branched := Centers.inter_observes.mp impossible
  change ((Head.int = Head.unit ∨ False) ∨ (Head.bool = Head.unit ∨ False)) at branched
  rcases branched with (h|h)|(h|h) <;> contradiction

#print axioms parameter_demand_needs_its_own_emission

end Compositional


/-- Stage at which the *existing* primitive solver declines a packet.
It is a diagnostic for the current implementation, not a new solver
or an assertion that a declined packet is uninhabited. -/
inductive DecisionUnknown where
  | explicitRow
  | resultValidity
  | capSelection
  deriving DecidableEq, Repr

/-- First failing stage; the three branches are disjoint and exhaust all
unknown outcomes of the existing primitive decision. -/
def primitiveDecisionUnknown (s : Scheme) : Option DecisionUnknown :=
  match PrimitiveCase.listRows s.bounds with
  | none => some .explicitRow
  | some bs =>
    match PrimitiveCase.typeValidityRows s.body with
    | none => some .resultValidity
    | some vs => if (PrimitiveCase.compiledSolver s (bs++vs)).isSome then none else some .capSelection

theorem primitiveDecisionUnknown_exact (s : Scheme) :
    primitiveSchemeDecision s = none ↔ (primitiveDecisionUnknown s).isSome = true := by
  unfold primitiveSchemeDecision PrimitiveCase.solveScheme primitiveDecisionUnknown
  cases rows : PrimitiveCase.listRows s.bounds with
  | none => simp [PrimitiveCase.mergeRows]
  | some bs =>
    cases checks : PrimitiveCase.typeValidityRows s.body with
    | none => simp [PrimitiveCase.mergeRows]
    | some vs =>
      cases flag : PrimitiveCase.compiledSolver s (bs++vs) <;>
        simp [PrimitiveCase.mergeRows,flag]

namespace Compositional

theorem new_call_solver_gap (f a : Scheme) :
    primitiveDecisionUnknown (call f a) = some .explicitRow ∧
      primitiveSchemeDecision (call f a) = none := ⟨rfl,rfl⟩

theorem new_projection_solver_gap (s : Scheme) (key : Nat) :
    primitiveDecisionUnknown (field s key) = some .explicitRow ∧
      primitiveSchemeDecision (field s key) = none := ⟨rfl,rfl⟩

/-- Expose the recursive emitter's actual packet without replacing the
public infer until the emitted vocabulary has an exact total solver. -/
def emitCompositional : Env → Expr → Option Scheme := emitExpr

theorem emitCompositional_exact (env : Env) (e : Expr) (s : Scheme)
    (selected : emitCompositional env e = some s) (t : MonoTy) :
    Typing env e t ↔ ∃ u, s.Instance u ∧ Subtype u t :=
  emitExpr_exact env e s selected t

#print axioms emitCompositional
#print axioms emitCompositional_exact
#print axioms new_call_solver_gap
#print axioms new_projection_solver_gap

end Compositional

#print axioms primitiveDecisionUnknown_exact


namespace Compositional

/-- A binder obligation stays on the demand side. Its target may mention any
fresh name allocated by a different node of the same packet. -/
private abbrev Needs (n : Nat) := List (Nat × Ty (Fin n) .demand)

private def checkNeeds {n : Nat} (c : CastTable) (inputs : List Demand)
    (x : Assignment n) : Needs n → Prop
  | [] => True
  | (index, need) :: rest =>
      (∃ d, inputs[index]? = some d ∧ (need.subst x).Valid ∧
        Guarantees c d (need.subst x)) ∧ checkNeeds c inputs x rest

private def here {n : Nat} : Needs n → Ty (Fin n) .demand
  | [] => .any
  | (0, need) :: rest => .inter need (here rest)
  | (_+1, _) :: rest => here rest

private def outside {n : Nat} : Needs n → Needs n
  | [] => []
  | (0, _) :: rest => outside rest
  | (k+1, need) :: rest => (k, need) :: outside rest

/-- Discharging the nearest binder combines exactly its own demands.
Other demands, including ones from the same argument expression, retain
their original targets with their de Bruijn indices decremented. -/
private theorem checkNeeds_peel {n : Nat} (c : CastTable) (d : Demand)
    (inputs : List Demand) (x : Assignment n) (r : Needs n) :
    checkNeeds c (d :: inputs) x r ↔
      ((here r).subst x).Valid ∧ Guarantees c d ((here r).subst x) ∧
        checkNeeds c inputs x (outside r) := by
  induction r with
  | nil =>
    constructor
    · intro _
      refine ⟨trivial,?_,trivial⟩
      intro k test got
      cases k <;> cases test <;> first | exact Ground.trivial_probe .. | contradiction
    · intro _
      trivial
  | cons z r ih =>
    obtain ⟨i,t⟩ := z
    cases i with
    | zero =>
      change ((∃ a, some d = some a ∧ (t.subst x).Valid ∧ Guarantees c a (t.subst x)) ∧
        checkNeeds c (d :: inputs) x r) ↔
        ((t.subst x).Valid ∧ ((here r).subst x).Valid) ∧
        Guarantees c d (.inter (t.subst x) ((here r).subst x)) ∧
        checkNeeds c inputs x (outside r)
      constructor
      · rintro ⟨⟨a,same,valid,guar⟩,h⟩
        cases Option.some.inj same
        obtain ⟨v,g,outer⟩ := ih.mp h
        exact ⟨⟨valid,v⟩,fun k q z => (Centers.inter_observes.mp z).elim (guar k q) (g k q),outer⟩
      · rintro ⟨⟨valid,v⟩,g,outer⟩
        refine ⟨⟨d,rfl,valid,fun k q h => g k q (Centers.inter_observes.mpr (.inl h))⟩,?_⟩
        exact ih.mpr ⟨v,fun k q h => g k q (Centers.inter_observes.mpr (.inr h)),outer⟩
    | succ i =>
      change ((∃ a, inputs[i]? = some a ∧ (t.subst x).Valid ∧ Guarantees c a (t.subst x)) ∧
        checkNeeds c (d :: inputs) x r) ↔
        ((here r).subst x).Valid ∧ Guarantees c d ((here r).subst x) ∧
        ((∃ a, inputs[i]? = some a ∧ (t.subst x).Valid ∧ Guarantees c a (t.subst x)) ∧
          checkNeeds c inputs x (outside r))
      constructor
      · rintro ⟨hit,h⟩
        obtain ⟨v,g,out⟩ := ih.mp h
        exact ⟨v,g,hit,out⟩
      · rintro ⟨v,g,hit,out⟩
        exact ⟨hit,ih.mpr ⟨v,g,out⟩⟩

private structure ScopedResult where
  packet : Scheme
  demands : Needs packet.parameters

private def abstract (r : ScopedResult) : ScopedResult :=
  ⟨⟨r.packet.parameters,r.packet.bounds,.arrow (here r.demands) r.packet.body⟩,
    outside r.demands⟩

private def locals (inputs : List Demand) (Γ : List Binding) : List Binding :=
  inputs.map Binding.parameter ++ Γ

/-- A scoped producer has soundness with all tables and a principal
witness with only the empty-table obligations. These are the right
directions for the frozen contravariant function type. -/
private def ValidInputs (inputs : List Demand) : Prop := ∀ d ∈ inputs, d.Valid

private def ScopedExact (depth : Nat) (E : List EnumDecl) (Γ : List Binding) (e : Expr)
    (r : ScopedResult) : Prop :=
  (∀ inputs (x : Assignment r.packet.parameters), inputs.length = depth → ValidInputs inputs → Coherent x →
    Rows x r.packet.bounds → (r.packet.body.subst x).Valid →
    (∀ c, checkNeeds c inputs x r.demands) →
    LocalTyping E (locals inputs Γ) e (r.packet.body.subst x)) ∧
  (∀ inputs t, inputs.length = depth → ValidInputs inputs → LocalTyping E (locals inputs Γ) e t →
    ∃ x : Assignment r.packet.parameters, Coherent x ∧ Rows x r.packet.bounds ∧
      checkNeeds CastTable.empty inputs x r.demands ∧ Subtype (r.packet.body.subst x) t)

/-- General lambda discharge. The body can be any syntactic form, and all
its producer and argument packets can contribute demands to this binder.
No constant, projection, or application pattern is inspected here. -/
private theorem abstract_exact {depth : Nat} {E : List EnumDecl} {Γ : List Binding}
    {e : Expr} {r : ScopedResult} (exactBody : ScopedExact (depth+1) E Γ e r) :
    ScopedExact depth E Γ (.lam e) (abstract r) := by
  constructor
  · intro inputs x count allValid coh rows valid outer
    change ((here r.demands).subst x).Valid ∧ (r.packet.body.subst x).Valid at valid
    let a := (here r.demands).subst x
    have reads : ∀ c, checkNeeds c (a :: inputs) x r.demands := fun c =>
      (checkNeeds_peel c a inputs x r.demands).mpr ⟨valid.1,fun _ _ h => h,outer c⟩
    have withInput : ValidInputs (a :: inputs) := fun d mem =>
      (List.mem_cons.mp mem).elim (fun eq => eq.symm ▸ valid.1) (allValid d)
    exact .lam valid.1
      (exactBody.1 (a :: inputs) x (congrArg (·+1) count) withInput coh rows valid.2 reads)
  · intro inputs t count allValid typed
    obtain ⟨d,out,dv,read,after⟩ := LambdaReads.lambda_base typed e rfl
    have withInput : ValidInputs (d :: inputs) := fun a mem =>
      (List.mem_cons.mp mem).elim (fun eq => eq.symm ▸ dv) (allValid a)
    obtain ⟨x,coh,rows,needs,sub⟩ :=
      exactBody.2 (d :: inputs) out (congrArg (·+1) count) withInput read
    obtain ⟨v,g,outer⟩ := (checkNeeds_peel CastTable.empty d inputs x r.demands).mp needs
    have domain := Application.arrow_observation_weakening v dv sub.1 sub.1
      g (fun _ _ _ h => h)
    have codomain := IdentityLambda.arrow_result_subtype d dv sub
    have combined := subTrans domain codomain
    exact ⟨x,coh,rows,outer,after.elim (fun eq => eq ▸ combined) (subTrans combined)⟩

#print axioms checkNeeds_peel
#print axioms abstract_exact

end Compositional


namespace Compositional

private structure CheckedResult where
  parameters : Nat
  rows : List (Bound (Fin parameters))
  target : Ty (Fin parameters) .demand
  needs : Needs parameters

/-- This mode does not round-trip through a producer. Its witness records
the precise demand at which the declarative judgment checks. -/
private def CheckedExact (depth : Nat) (E : List EnumDecl) (Γ : List Binding)
    (e : Expr) (r : CheckedResult) : Prop :=
 (∀ inputs (x : Assignment r.parameters), inputs.length = depth → ValidInputs inputs → Coherent x →
    Rows x r.rows → (r.target.subst x).Valid →
    (∀ c, checkNeeds c inputs x r.needs) →
    LocalTyping E (locals inputs Γ) e (r.target.subst x)) ∧
 (∀ inputs (d : Demand), inputs.length = depth → ValidInputs inputs → d.Valid →
    LocalTyping E (locals inputs Γ) e d →
    ∃ x : Assignment r.parameters, Coherent x ∧ Rows x r.rows ∧
      checkNeeds CastTable.empty inputs x r.needs ∧ r.target.subst x = d)

private theorem local_lookup {inputs : List Demand} {Γ : List Binding} {j : Nat}
    {d : Demand} (got : inputs[j]? = some d) :
    (locals inputs Γ)[j]? = some (.parameter d) := by
  have h : j < inputs.length := List.getElem?_eq_some_iff.mp got |>.1
  rw [locals, List.getElem?_append_left (by simpa using h), List.getElem?_map, got]
  rfl

private abbrev paramNeed (index : Nat) (path : List Nat) : CheckedResult :=
  ⟨1, [], .param 0, [(index,LambdaReads.pathNeed path (.param 0))]⟩

private def onlyDemand (d : Demand) : Assignment 1
  | .demand, _ => d
  | .producer, _ => .any

/-- All lexical reads through a parameter use the same demand rule. The
binder reads the original demand even when no producer can represent it. -/
private theorem paramNeed_exact {depth : Nat} {E : List EnumDecl} {Γ : List Binding}
    (index : Nat) (path : List Nat) (inScope : index < depth) :
    CheckedExact depth E Γ (ScopedLambda.access index path) (paramNeed index path) := by
  constructor
  · intro inputs x count allValid coherent rows valid needs
    change (x .demand 0).Valid at valid
    let d := x .demand 0
    have read (c : CastTable) := (needs c).1
    obtain ⟨input,hit,_,_⟩ := read CastTable.empty
    apply parameter_path_check_sound index path input d (local_lookup hit) valid
    intro c
    obtain ⟨value,eq,_,good⟩ := read c
    have same : value = input := Option.some.inj (eq.symm.trans hit)
    rw [same,LambdaReads.pathNeed_subst] at good
    exact good
  · intro inputs target count allValid valid typed
    have hit : index < inputs.length := count.symm ▸ inScope
    let input := inputs[index]'hit
    have atInput : inputs[index]? = some input := List.getElem?_eq_getElem hit
    have iv := allValid input (List.getElem_mem hit)
    let x := onlyDemand target
    refine ⟨x, (fun _ => ⟨valid,trivial,positive_any target⟩),
      (fun _ impossible => (List.not_mem_nil impossible).elim), ?_, rfl⟩
    refine ⟨⟨input,atInput,?_,?_⟩,trivial⟩
    · rw [LambdaReads.pathNeed_subst]
      exact LambdaReads.pathNeed_valid path target valid
    · rw [LambdaReads.pathNeed_subst]
      exact (parameter_path_check_principal typed) index path input rfl (local_lookup atInput) iv

#print axioms paramNeed_exact

end Compositional


namespace Compositional

private def renameNeeds {n m : Nat} (f : Fin n → Fin m) (r : Needs n) : Needs m :=
  r.map (fun (k,t) => (k,Application.rename f t))

private theorem checkNeeds_via {n m : Nat} (c : CastTable) (inputs : List Demand)
    (f : Fin n → Fin m) (x : Assignment m) (r : Needs n) :
    checkNeeds c inputs x (renameNeeds f r) ↔ checkNeeds c inputs (via f x) r := by
  induction r with
  | nil => rfl
  | cons head r ih =>
    obtain ⟨k,t⟩ := head
    change ((∃ v, inputs[k]? = some v ∧ ((Application.rename f t).subst x).Valid ∧
      Guarantees c v ((Application.rename f t).subst x)) ∧ checkNeeds c inputs x (renameNeeds f r)) ↔ _
    rw [Application.subst_rename,ih]
    rfl

private theorem checkNeeds_append {n : Nat} (c : CastTable) (inputs : List Demand)
    (x : Assignment n) (r s : Needs n) :
    checkNeeds c inputs x (r ++ s) ↔ checkNeeds c inputs x r ∧ checkNeeds c inputs x s := by
  induction r with
  | nil => exact ⟨fun h => ⟨trivial,h⟩, And.right⟩
  | cons a r ih =>
    obtain ⟨k,t⟩ := a
    change (_ ∧ checkNeeds c inputs x (r++s)) ↔ (_ ∧ checkNeeds c inputs x r) ∧ _
    rw [ih, and_assoc]

private def appCount (f : ScopedResult) (a : CheckedResult) : Nat :=
    f.packet.parameters + a.parameters + 1
private def appLeft (f : ScopedResult) (a : CheckedResult) : Fin f.packet.parameters → Fin (appCount f a) :=
    Application.left 1 ∘ Application.left a.parameters
private def appRight (f : ScopedResult) (a : CheckedResult) : Fin a.parameters → Fin (appCount f a) :=
    Application.left 1 ∘ Application.right f.packet.parameters
private def appOut (f : ScopedResult) (a : CheckedResult) : Fin (appCount f a) :=
    Application.right (f.packet.parameters+a.parameters) (0 : Fin 1)

private def appRows (f : ScopedResult) (a : CheckedResult) : List (Bound (Fin (appCount f a))) :=
  let l := appLeft f a
  let r := appRight f a
  .subtype (Application.rename l f.packet.body)
    (.arrow (Application.rename (p := .demand) r a.target) (.param (appOut f a))) ::
    f.packet.bounds.map (Application.mapBound l) ++ a.rows.map (Application.mapBound r)

private def scopedApp (f : ScopedResult) (a : CheckedResult) : ScopedResult :=
  ⟨⟨appCount f a,appRows f a,.param (appOut f a)⟩,
    renameNeeds (appLeft f a) f.demands ++ renameNeeds (appRight f a) a.needs⟩

private theorem appRows_split (f : ScopedResult) (a : CheckedResult) (x : Assignment (appCount f a)) :
    Rows x (appRows f a) ↔
      Subtype (f.packet.body.subst (via (appLeft f a) x))
        (.arrow (a.target.subst (via (appRight f a) x)) (x .producer (appOut f a))) ∧
      Rows (via (appLeft f a) x) f.packet.bounds ∧ Rows (via (appRight f a) x) a.rows := by
  simp only [appRows, rows_cons, rows_append, via_rows, and_assoc]
  change (Subtype ((Application.rename (appLeft f a) f.packet.body).subst x)
    (.arrow ((Application.rename (p := .demand) (appRight f a) a.target).subst x)
      (x .producer (appOut f a))) ∧
    Rows (via (appLeft f a) x) f.packet.bounds ∧ Rows (via (appRight f a) x) a.rows) ↔ _
  rw [Application.subst_rename,Application.subst_rename]
  rfl

private theorem appNeeds_split (f : ScopedResult) (a : CheckedResult) (x : Assignment (appCount f a))
    (c : CastTable) (inputs : List Demand) :
    checkNeeds c inputs x (scopedApp f a).demands ↔
      checkNeeds c inputs (via (appLeft f a) x) f.demands ∧
      checkNeeds c inputs (via (appRight f a) x) a.needs := by
  change checkNeeds c inputs x (renameNeeds _ _ ++ renameNeeds _ _) ↔ _
  rw [checkNeeds_append,checkNeeds_via,checkNeeds_via]

/-- Application uses the argument's checked packet directly. In
particular, it is not necessary to give the argument a producer type
that accepts the requested intersection. -/
private theorem scopedApp_exact {depth : Nat} {E : List EnumDecl} {Γ : List Binding} {fn arg : Expr}
    {f : ScopedResult} {a : CheckedResult}
    (fExact : ScopedExact depth E Γ fn f) (aExact : CheckedExact depth E Γ arg a) :
    ScopedExact depth E Γ (.app fn arg) (scopedApp f a) := by
  constructor
  · intro inputs x count iv coh rows _ needs
    obtain ⟨rel,lf,ra⟩ := (appRows_split f a x).mp rows
    have ff := fExact.1 inputs (via (appLeft f a) x) count iv
      (via_coherent _ _ coh) lf rel.1 (fun c => ((appNeeds_split f a x c inputs).mp (needs c)).1)
    have aa := aExact.1 inputs (via (appRight f a) x) count iv
      (via_coherent _ _ coh) ra rel.2.1.1 (fun c => ((appNeeds_split f a x c inputs).mp (needs c)).2)
    exact .app (.subsume ff rel) aa
  · intro inputs t count iv typed
    obtain ⟨dom,out,fnTyped,argTyped,last⟩ := invert_application typed fn arg rfl
    obtain ⟨l,lc,lr,ln,rel⟩ := fExact.2 inputs (.arrow dom out) count iv fnTyped
    obtain ⟨r,rc,rr,rn,target⟩ := aExact.2 inputs dom count iv rel.2.1.1 argTyped
    let x : Assignment (appCount f a) := LambdaReads.joined (LambdaReads.joined l r) (oneValue out)
    have lx : via (appLeft f a) x = l := by
      funext p i
      change LambdaReads.joined (LambdaReads.joined l r) (oneValue out) p
        (Application.left 1 (Application.left a.parameters i)) = l p i
      rw [LambdaReads.joined_left,LambdaReads.joined_left]
    have rx : via (appRight f a) x = r := by
      funext p i
      change LambdaReads.joined (LambdaReads.joined l r) (oneValue out) p
        (Application.left 1 (Application.right f.packet.parameters i)) = r p i
      rw [LambdaReads.joined_left,LambdaReads.joined_right]
    have ox : x .producer (appOut f a) = out := by
      change LambdaReads.joined (LambdaReads.joined l r) (oneValue out) .producer
        (Application.right (f.packet.parameters+a.parameters) (0 : Fin 1)) = out
      rw [LambdaReads.joined_right]
      rfl
    refine ⟨x,LambdaReads.joined_coherent _ _ (LambdaReads.joined_coherent l r lc rc)
      (oneValue_coh out rel.2.1.2), ?_, ?_, ?_⟩
    · apply (appRows_split f a x).mpr
      rw [lx,rx,ox,target]
      exact ⟨rel,lr,rr⟩
    · apply (appNeeds_split f a x _ inputs).mpr
      rw [lx,rx]
      exact ⟨ln,rn⟩
    · change Subtype (x .producer (appOut f a)) t
      rw [ox]
      exact last.elim (fun eq => eq ▸ subRefl out rel.2.1.2) id

#print axioms appRows_split
#print axioms scopedApp_exact

end Compositional


namespace Compositional

private theorem parameter_path_read {E : List EnumDecl} {Γ : List Binding}
    (j : Nat) (path : List Nat) (d : Demand) (v : MonoTy)
    (atBinder : Γ[j]? = some (.parameter d)) (ok : v.Valid)
    (canRead : ∀ c, Guarantees c d (LambdaReads.pathNeed path v)) :
    LocalTyping E Γ (ScopedLambda.access j path) v := by
  induction path generalizing v with
  | nil => exact .var atBinder (.parameter ok canRead)
  | cons k tail ih => exact .field (ih _ ⟨ok,trivial⟩ canRead)

private abbrev paramValue (index : Nat) (path : List Nat) : ScopedResult :=
  ⟨⟨1,[],.param 0⟩,[(index,LambdaReads.pathNeed path (.param 0))]⟩

private def bothViews (a : Demand) (b : MonoTy) : Assignment 1
  | .demand, _ => a
  | .producer, _ => b

/-- For a producing occurrence there really are two views of the fresh
name: one obligation belongs to the binder, and coherence licenses the
separate offered result. A checked occurrence has no such extra step. -/
private theorem paramValue_exact {depth : Nat} {E : List EnumDecl} {Γ : List Binding}
    (index : Nat) (path : List Nat) (scope : index < depth) :
    ScopedExact depth E Γ (ScopedLambda.access index path) (paramValue index path) := by
  constructor
  · intro inputs x count iv coherent rows valid needs
    change (x .producer 0).Valid at valid
    let d := x .demand 0
    let v := x .producer 0
    have get (c : CastTable) := (needs c).1
    obtain ⟨input,hit,_,_⟩ := get CastTable.empty
    apply parameter_path_read index path input v (local_lookup hit) valid
    intro c
    obtain ⟨a,eq,_,h⟩ := get c
    have same : a = input := Option.some.inj (eq.symm.trans hit)
    rw [same,LambdaReads.pathNeed_subst] at h
    exact fun k q z => h k q
      (LambdaReads.pathNeed_guarantees path c ((coherent 0).2.2 c) k q z)
  · intro inputs target count allValid typed
    have hit : index < inputs.length := count.symm ▸ scope
    let input := inputs[index]'hit
    have atInput : inputs[index]? = some input := List.getElem?_eq_getElem hit
    have iv := allValid input (List.getElem_mem hit)
    obtain ⟨a,b,valid,coh,reads,lower⟩ :=
      ScopedLambda.access_principal index path iv (local_lookup atInput) target typed
    let x := bothViews a b
    refine ⟨x, (fun _ => ⟨valid,lower.1,coh⟩),
      (fun _ absent => (List.not_mem_nil absent).elim),?_,lower⟩
    refine ⟨⟨input,atInput,?_,?_⟩,trivial⟩
    · rw [LambdaReads.pathNeed_subst]
      exact LambdaReads.pathNeed_valid path a valid
    · rw [LambdaReads.pathNeed_subst]
      exact reads CastTable.empty

#print axioms paramValue_exact

end Compositional


namespace Compositional

private abbrev recoverProducer (E : List EnumDecl) (Γ : List Binding) (e : Expr) : Prop :=
  ∀ d : Demand, LocalTyping E Γ e d →
    ∃ t : MonoTy, LocalTyping E Γ e t ∧ Accepts CastTable.empty t d

private theorem application_recover (E : List EnumDecl) (Γ : List Binding) (f a : Expr) :
    recoverProducer E Γ (.app f a) := by
  intro d t
  cases t with
  | check u accepted => exact ⟨_,u,accepted⟩

private theorem lambda_recover (E : List EnumDecl) (Γ : List Binding) (body : Expr) :
    recoverProducer E Γ (.lam body) := by
  intro d t
  cases t with
  | check u accepted => exact ⟨_,u,accepted⟩

private theorem literal_recover (E : List EnumDecl) (Γ : List Binding) (lit : Literal) :
    recoverProducer E Γ (.lit lit) := by
  intro d t
  cases t with
  | check u accepted => exact ⟨_,u,accepted⟩

private def checkLeft (r : ScopedResult) : Fin r.packet.parameters → Fin (r.packet.parameters+1) :=
  Application.left 1

private def checkSlot (r : ScopedResult) : Fin (r.packet.parameters+1) := Application.right r.packet.parameters (0 : Fin 1)

private def fromProducer (r : ScopedResult) : CheckedResult :=
  ⟨r.packet.parameters+1,
    .accepts (Application.rename (checkLeft r) r.packet.body) (.param (checkSlot r)) ::
      r.packet.bounds.map (Application.mapBound (checkLeft r)), .param (checkSlot r),
    renameNeeds (checkLeft r) r.demands⟩

private theorem fromProducer_rows (r : ScopedResult) (x : Assignment (r.packet.parameters+1)) :
    Rows x (fromProducer r).rows ↔
      Accepts CastTable.empty (r.packet.body.subst (via (checkLeft r) x)) (x .demand (checkSlot r)) ∧
        Rows (via (checkLeft r) x) r.packet.bounds := by
  simp only [fromProducer, rows_cons, via_rows]
  change (Accepts CastTable.empty ((Application.rename (checkLeft r) r.packet.body).subst x)
      (x .demand (checkSlot r)) ∧ Rows (via (checkLeft r) x) r.packet.bounds) ↔ _
  rw [Application.subst_rename]
  rfl

/-- Check a producer when the declarative rules admit that factorization.
This is deliberately not the rule used to check a local parameter. -/
private theorem fromProducer_exact {depth : Nat} {E : List EnumDecl} {Γ : List Binding} {e : Expr}
    {r : ScopedResult} (exact : ScopedExact depth E Γ e r)
    (canRecover : ∀ inputs, recoverProducer E (locals inputs Γ) e) :
    CheckedExact depth E Γ e (fromProducer r) := by
  constructor
  · intro inputs x count iv coh rows _ needs
    change Assignment (r.packet.parameters+1) at x
    obtain ⟨fit,old⟩ := (fromProducer_rows r x).mp rows
    exact .check (exact.1 inputs _ count iv (via_coherent _ _ coh) old fit.1
      (fun c => (checkNeeds_via c inputs _ x _).mp (needs c))) fit
  · intro inputs d count iv dv checked
    obtain ⟨t,found,good⟩ := canRecover inputs d checked
    obtain ⟨a,c,old,needs,below⟩ := exact.2 inputs t count iv found
    let left := checkLeft r
    let x : Assignment (r.packet.parameters+1) := LambdaReads.joined a (onlyDemand d)
    have hL : via left x = a := joined_left _ _
    have hR : x .demand (checkSlot r) = d := LambdaReads.joined_right a (onlyDemand d) .demand 0
    have hC : Coherent (onlyDemand d) := fun _ => ⟨dv,trivial,positive_any d⟩
    refine ⟨x,LambdaReads.joined_coherent _ _ c hC,?_,?_,hR⟩
    · apply (fromProducer_rows r x).mpr
      rw [hR]
      change Accepts CastTable.empty (r.packet.body.subst (via left x)) d ∧ Rows (via left x) r.packet.bounds
      rw [hL]
      exact ⟨below.2.2 _ _ good,old⟩
    · apply (checkNeeds_via CastTable.empty inputs left x _).mpr
      rwa [hL]

private def litScoped (v : Literal) : ScopedResult := ⟨literalScheme v,[]⟩

private def LitBelow (v : Literal) (e : Expr) : {p : Polarity} → Ty Empty p → Prop
  | .producer,t => e = .lit v → Subtype (literalType v) t
  | .demand,_ => True

private theorem litScoped_below (v : Literal) {E : List EnumDecl} {Γ : List Binding} {e : Expr}
    {p : Polarity} {t : Ty Empty p} (h : LocalTyping E Γ e t) : LitBelow v e t := by
  induction h using LocalTyping.rec (motive_2 := fun _ {_} _ _ => True)
    (motive_3 := fun _ _ _ _ => True) (motive_4 := fun _ _ _ _ _ => True)
  all_goals try (intros; exact True.intro)
  case lit _ v' =>
    intro eq
    cases Expr.lit.inj eq
    exact subRefl _ (literal_valid v)
  case subsume _ _ _ _ _ sub ih =>
    exact fun eq => subTrans (ih eq) sub
  all_goals
    first
    | (intro eq; cases eq)
    | (rename_i p _ _ _ _ _; cases p <;> first | trivial | (intro eq; cases eq))
    | (unfold LitBelow; split <;> first | trivial | (intro eq; cases eq))

private theorem litScoped_exact (depth : Nat) (E : List EnumDecl) (Γ : List Binding) (v : Literal) :
    ScopedExact depth E Γ (.lit v) (litScoped v) := by
  constructor
  · intro _ x _ _ _ _ _ _
    have zero : (literalScheme v).body.subst x = literalType v := by cases v <;> rfl
    change LocalTyping E _ (.lit v) ((literalScheme v).body.subst x)
    rw [zero]
    exact .lit
  · intro _ _ _ _ h
    obtain ⟨a,c,r,_,eq⟩ := instance_read _ (literal_instance v)
    exact ⟨a,c,r,trivial,eq.symm ▸ litScoped_below v h rfl⟩

#print axioms fromProducer_exact
#print axioms litScoped_exact

end Compositional


namespace Compositional

/-- One structural fold returns the producing and checking packet of each
term. In a call, only the actual argument's checking packet is used. -/
private def emitScoped (depth : Nat) (e : Expr) : Option (ScopedResult × CheckedResult) :=
  match e with
  | .var index =>
    if index < depth then some (paramValue index [],paramNeed index []) else none
  | .lit v =>
    let p := litScoped v
    some (p,fromProducer p)
  | .lam body => do
    let (p,_) ← emitScoped (depth+1) body
    let f := abstract p
    pure (f,fromProducer f)
  | .app fn arg => do
    let (f,_) ← emitScoped depth fn
    let (_,a) ← emitScoped depth arg
    let out := scopedApp f a
    pure (out,fromProducer out)
  | _ => none
termination_by structural e

private theorem emitScoped_exact (e : Expr) (depth : Nat) {p : ScopedResult} {k : CheckedResult}
    (r : emitScoped depth e = some (p,k)) (E : List EnumDecl) (Γ : List Binding) :
    ScopedExact depth E Γ e p ∧ CheckedExact depth E Γ e k := by
  cases e with
  | var i =>
    by_cases b : i < depth
    · have eq : (paramValue i [],paramNeed i []) = (p,k) :=
        Option.some.inj (by simpa [emitScoped,b] using r)
      cases eq
      exact ⟨paramValue_exact i [] b,paramNeed_exact i [] b⟩
    · simp [emitScoped,b] at r
  | lit v =>
    have eq : (litScoped v,fromProducer (litScoped v)) = (p,k) := Option.some.inj r
    cases eq
    exact ⟨litScoped_exact _ _ _ _,fromProducer_exact (litScoped_exact _ _ _ _)
      (fun ctx => literal_recover E (locals ctx Γ) v)⟩
  | lam body =>
    cases h : emitScoped (depth+1) body with
    | none => simp [emitScoped,h] at r
    | some pair =>
      obtain ⟨b,j⟩ := pair
      have eq : (abstract b,fromProducer (abstract b)) = (p,k) :=
        Option.some.inj (by simpa [emitScoped,h] using r)
      cases eq
      have f := abstract_exact (emitScoped_exact body (depth+1) h E Γ).1
      exact ⟨f,fromProducer_exact f (fun ctx => lambda_recover E (locals ctx Γ) body)⟩
  | app fn arg =>
    cases h : emitScoped depth fn with
    | none => simp [emitScoped,h] at r
    | some fPacket =>
      cases j : emitScoped depth arg with
      | none => simp [emitScoped,h,j] at r
      | some aPacket =>
        obtain ⟨f,fc⟩ := fPacket
        obtain ⟨a,ac⟩ := aPacket
        have eq : (scopedApp f ac,fromProducer (scopedApp f ac)) = (p,k) :=
          Option.some.inj (by simpa [emitScoped,h,j] using r)
        cases eq
        have app := scopedApp_exact (emitScoped_exact fn depth h E Γ).1
          (emitScoped_exact arg depth j E Γ).2
        exact ⟨app,fromProducer_exact app (fun ctx => application_recover E (locals ctx Γ) fn arg)⟩
  | _ => simp [emitScoped] at r
termination_by structural e

private def NeedScope {n : Nat} (depth : Nat) (r : Needs n) : Prop :=
  ∀ a ∈ r, a.1 < depth

private theorem scope_outside {n : Nat} (depth : Nat) (r : Needs n) :
    NeedScope (depth+1) r → NeedScope depth (outside r) := by
  induction r with
  | nil =>
    intro _ _ no
    cases no
  | cons h t ih =>
    obtain ⟨n,v⟩ := h
    have take (all : NeedScope (depth+1) ((n,v)::t)) : NeedScope (depth+1) t :=
      fun h mem => all h (.tail _ mem)
    intro all
    cases n with
    | zero => exact ih (take all)
    | succ i =>
      intro a mem
      rcases List.mem_cons.mp mem with rfl | inTail
      · exact Nat.lt_of_succ_lt_succ (all (i+1,v) (.head _))
      · exact ih (take all) a inTail

private theorem scope_rename {n m : Nat} (depth : Nat) (f : Fin n → Fin m) (r : Needs n)
    (src : NeedScope depth r) : NeedScope depth (renameNeeds f r) := by
  intro a mem
  obtain ⟨⟨j,t⟩,seen,rfl⟩ := List.mem_map.mp mem
  exact src (j,t) seen

private theorem scope_mem_app {n : Nat} {r s : Needs n} {depth : Nat}
    (a : NeedScope depth r) (b : NeedScope depth s) : NeedScope depth (r++s) :=
  fun v mem => (List.mem_append.mp mem).elim (a v) (b v)

private theorem emitScoped_bounded (e : Expr) (depth : Nat) {p : ScopedResult} {k : CheckedResult}
    (r : emitScoped depth e = some (p,k)) :
    NeedScope depth p.demands ∧ NeedScope depth k.needs := by
  cases e with
  | var i =>
    by_cases b : i < depth
    · have eq : (paramValue i [],paramNeed i []) = (p,k) :=
        Option.some.inj (by simpa [emitScoped,b] using r)
      cases eq
      constructor <;> (intro v mem; obtain rfl := List.mem_singleton.mp mem; exact b)
    · simp [emitScoped,b] at r
  | lit v =>
    have eq : (litScoped v,fromProducer (litScoped v)) = (p,k) := Option.some.inj r
    cases eq
    exact ⟨(fun _ mem => (List.not_mem_nil mem).elim),
      (fun _ mem => (List.not_mem_nil mem).elim)⟩
  | lam body =>
    cases h : emitScoped (depth+1) body with
    | none => simp [emitScoped,h] at r
    | some pair =>
      obtain ⟨b,j⟩ := pair
      have eq : (abstract b,fromProducer (abstract b)) = (p,k) :=
        Option.some.inj (by simpa [emitScoped,h] using r)
      cases eq
      have lo := scope_outside depth b.demands (emitScoped_bounded body (depth+1) h).1
      exact ⟨lo,scope_rename depth _ _ lo⟩
  | app fn arg =>
    cases h : emitScoped depth fn with
    | none => simp [emitScoped,h] at r
    | some fPacket =>
      cases j : emitScoped depth arg with
      | none => simp [emitScoped,h,j] at r
      | some aPacket =>
        obtain ⟨f,fc⟩ := fPacket
        obtain ⟨a,ac⟩ := aPacket
        have eq : (scopedApp f ac,fromProducer (scopedApp f ac)) = (p,k) :=
          Option.some.inj (by simpa [emitScoped,h,j] using r)
        cases eq
        have combine : NeedScope depth (scopedApp f ac).demands :=
          scope_mem_app (scope_rename depth _ _ (emitScoped_bounded fn depth h).1)
            (scope_rename depth _ _ (emitScoped_bounded arg depth j).2)
        exact ⟨combine,scope_rename depth _ _ combine⟩
  | _ => simp [emitScoped] at r
termination_by structural e

/-- Closed terms in the structural binder fragment emit one ordinary finite
scheme. This is separate from public inference until the total solver and
the remaining grammar are connected. -/
def emitScopedCore (e : Expr) : Option Scheme :=
  (emitScoped 0 e).map fun p => p.1.packet

theorem emitScopedCore_exact (env : Env) (e : Expr) (s : Scheme)
    (emits : emitScopedCore e = some s) (t : MonoTy) :
    Typing env e t ↔ ∃ u, s.Instance u ∧ Subtype u t := by
  obtain ⟨⟨p,k⟩,got,eq⟩ := Option.map_eq_some_iff.mp emits
  change p.packet = s at eq
  subst s
  have h := (emitScoped_exact e 0 got env.enums (env.locals.map Binding.signature)).1
  have none : p.demands = [] := by
    cases a : p.demands with
    | nil => rfl
    | cons b r =>
      have bad := (emitScoped_bounded e 0 got).1 b (by rw [a]; exact .head _)
      exact (Nat.not_lt_zero _ bad).elim
  have iv : ValidInputs [] := fun _ false => (List.not_mem_nil false).elim
  constructor
  · intro typed
    obtain ⟨x,c,rows,_,lower⟩ := h.2 [] t rfl iv typed
    exact ⟨_,instance_write _ x c rows lower.1,lower⟩
  · rintro ⟨u,inst,below⟩
    obtain ⟨x,c,rows,valid,rfl⟩ := instance_read _ inst
    exact .subsume (h.1 [] x rfl iv c rows valid (fun _ => by rw [none]; trivial)) below

#print axioms emitScopedCore
#print axioms emitScopedCore_exact

end Compositional


namespace Compositional

/-- The fragment is closed under arbitrary nesting of lambda and application,
without a syntactic restriction on either child. This says only whether a
packet can be formed, not whether its rows have a solution. -/
inductive ScopedCoreSyntax : Nat → Expr → Prop where
  | var {depth index : Nat} : index < depth → ScopedCoreSyntax depth (.var index)
  | lit (depth : Nat) (v : Literal) : ScopedCoreSyntax depth (.lit v)
  | lam {depth : Nat} {body : Expr} :
      ScopedCoreSyntax (depth+1) body → ScopedCoreSyntax depth (.lam body)
  | app {depth : Nat} {f a : Expr} :
      ScopedCoreSyntax depth f → ScopedCoreSyntax depth a → ScopedCoreSyntax depth (.app f a)

private theorem scopedSyntax_emits {d : Nat} {e : Expr} (shape : ScopedCoreSyntax d e) :
    ∃ r, emitScoped d e = some r := by
  induction shape with
  | @var depth index h => exact ⟨(paramValue index [],paramNeed index []),by simp [emitScoped,h]⟩
  | lit => exact ⟨_,rfl⟩
  | lam _ ih =>
    obtain ⟨⟨p,k⟩,hit⟩ := ih
    exact ⟨(abstract p,fromProducer (abstract p)),by simp [emitScoped,hit]⟩
  | app _ _ f a =>
    obtain ⟨⟨f,j⟩,hit⟩ := f
    obtain ⟨⟨i,a⟩,got⟩ := a
    exact ⟨(scopedApp f a,fromProducer (scopedApp f a)),by simp [emitScoped,hit,got]⟩

theorem emitScopedCore_covers {e : Expr} (shape : ScopedCoreSyntax 0 e) :
    ∃ s, emitScopedCore e = some s := by
  obtain ⟨⟨p,k⟩,yes⟩ := scopedSyntax_emits shape
  exact ⟨p.packet,by simp [emitScopedCore,yes]⟩

#print axioms emitScopedCore_covers

end Compositional


namespace Compositional

private theorem singletonRecordChecks (key : Nat) {s : MonoTy} {d : Demand}
    (ok : Accepts CastTable.empty s d) :
    Accepts CastTable.empty (.record (.cons key s .nil)) (.record (.cons key d .nil)) := by
  refine ⟨⟨ok.1,trivial⟩,⟨ok.2.1,trivial⟩,?_⟩
  intro n q read
  cases q <;> try (cases n <;> exact read)
  case field label t =>
    rw [fieldAtCons] at read ⊢
    by_cases h : key = label
    · simp only [ite_eq_left h] at read ⊢
      exact ok.2.2 n t read
    · simp only [ite_eq_right h] at read ⊢
      cases n <;> contradiction

/-- A checked projection may always be pushed into the same field demand on
its source. The theorem keeps direct demand derivations and producer
subsumptions; it never forces a positive producer for a checked base. -/
theorem checkedField_iff {E : List EnumDecl} {Γ : List Binding}
    (source : Expr) (key : Nat) (d : Demand) :
    LocalTyping E Γ (.field source key) d ↔
      LocalTyping E Γ source (.record (.cons key d .nil)) := by
  constructor
  · intro typed
    cases typed with
    | field req => exact req
    | check value fit =>
      obtain ⟨leaf,sourceValue,lower⟩ := LambdaReads.projection_base value source key rfl
      have fits : Accepts CastTable.empty leaf d :=
        lower.elim (fun eq => eq.symm ▸ fit) (fun below => below.2.2 _ _ fit)
      exact .check sourceValue (singletonRecordChecks key fits)
  · exact .field

#print axioms checkedField_iff

end Compositional


namespace Compositional

private inductive CheckSink (n : Nat) where
  | direct (index : Nat)
  | produced (value : Ty (Fin n) .producer)

/-- The expression's requested type is not a second synthesized type.
There is one external demand and a constructive place to use it. -/
private structure CheckPlan where
  size : Nat
  rows : List (Bound (Fin size))
  needs : Needs size
  path : List Nat
  sink : CheckSink size

private def CheckPlan.deliver (k : CheckPlan) (x : Assignment k.size)
    (inputs : List Demand) (c : CastTable) (d : Demand) : Prop :=
  let wish := LambdaReads.pathNeed k.path d
  match k.sink with
  | .direct i => ∃ a, inputs[i]? = some a ∧ wish.Valid ∧ Guarantees c a wish
  | .produced s => Accepts CastTable.empty (s.subst x) wish

private def PlanExact (depth : Nat) (E : List EnumDecl) (Γ : List Binding)
    (e : Expr) (k : CheckPlan) : Prop :=
  (∀ inputs (x : Assignment k.size) (d : Demand), inputs.length = depth →
    ValidInputs inputs → Coherent x → d.Valid → Rows x k.rows →
    (∀ c, checkNeeds c inputs x k.needs ∧ k.deliver x inputs c d) →
    LocalTyping E (locals inputs Γ) e d) ∧
  (∀ inputs (d : Demand), inputs.length = depth → ValidInputs inputs →
    d.Valid → LocalTyping E (locals inputs Γ) e d →
    ∃ x : Assignment k.size, Coherent x ∧ Rows x k.rows ∧
      checkNeeds CastTable.empty inputs x k.needs ∧
      k.deliver x inputs CastTable.empty d)

private abbrev directPlan (index : Nat) : CheckPlan := ⟨0,[],[],[],.direct index⟩

private def producerPlan (r : ScopedResult) : CheckPlan :=
   ⟨r.packet.parameters,r.packet.bounds,r.demands,[],.produced r.packet.body⟩

private def planField (k : CheckPlan) (key : Nat) : CheckPlan :=
  {k with path := key :: k.path}

private theorem directPlan_exact {depth : Nat} {E : List EnumDecl} {Γ : List Binding}
    (index : Nat) (scope : index < depth) :
    PlanExact depth E Γ (.var index) (directPlan index) := by
  constructor
  · intro inputs x d count iv c v rows obligations
    have get (c : CastTable) := (obligations c).2
    obtain ⟨input,got,_,_⟩ := get CastTable.empty
    apply LocalTyping.var (local_lookup got)
    apply BindingTyping.parameter v
    intro c
    obtain ⟨i,eq,_,fit⟩ := get c
    have same : i = input := Option.some.inj (eq.symm.trans got)
    exact same ▸ fit
  · intro inputs d count iv dv typed
    have hit : index < inputs.length := count.symm ▸ scope
    let a := inputs[index]'hit
    have lookup : inputs[index]? = some a := List.getElem?_eq_getElem hit
    have valid := iv a (List.getElem_mem hit)
    let x : Assignment 0 := fun _ i => Fin.elim0 i
    refine ⟨x,fun i => Fin.elim0 i,fun _ h => (List.not_mem_nil h).elim,trivial,?_⟩
    exact ⟨a,lookup,dv,(parameter_path_check_principal typed) index [] a rfl (local_lookup lookup) valid⟩

private theorem producerPlan_exact_at {depth : Nat} {E : List EnumDecl} {Γ : List Binding}
    {e : Expr} {r : ScopedResult} (exact : ScopedExact depth E Γ e r)
    (canRecover : ∀ inputs : List Demand, inputs.length = depth → recoverProducer E (locals inputs Γ) e) :
    PlanExact depth E Γ e (producerPlan r) := by
  constructor
  · intro inputs x d count iv c dv rows packet
    have checks := (packet CastTable.empty).2
    exact .check (exact.1 inputs x count iv c rows checks.1 (fun c => (packet c).1)) checks
  · intro inputs d count iv dv typed
    obtain ⟨t,proof,check⟩ := canRecover inputs count d typed
    obtain ⟨x,c,r,n,low⟩ := exact.2 inputs t count iv proof
    exact ⟨x,c,r,n,low.2.2 CastTable.empty d check⟩

private theorem producerPlan_exact {depth : Nat} {E : List EnumDecl} {Γ : List Binding}
    {e : Expr} {r : ScopedResult} (exact : ScopedExact depth E Γ e r)
    (canRecover : ∀ inputs, recoverProducer E (locals inputs Γ) e) :
    PlanExact depth E Γ e (producerPlan r) :=
  producerPlan_exact_at exact (fun ctx _ => canRecover ctx)

private theorem planField_deliver (p : CheckPlan) (key : Nat)
    (x : Assignment p.size) (inputs : List Demand) (c : CastTable) (d : Demand) :
    (planField p key).deliver x inputs c d ↔
      p.deliver x inputs c (.record (.cons key d .nil)) := by
  rcases p with ⟨n,rows,needs,path,sink⟩
  cases sink <;> simp only [planField,CheckPlan.deliver,LambdaReads.pathNeed]

private theorem planField_exact {depth : Nat} {E : List EnumDecl} {Γ : List Binding}
    {s : Expr} {p : CheckPlan} (key : Nat) (rec : PlanExact depth E Γ s p) :
    PlanExact depth E Γ (.field s key) (planField p key) := by
  constructor
  · intro inputs x d count iv coh dv rows fit
    apply (checkedField_iff s key d).mpr
    refine rec.1 inputs x (.record (.cons key d .nil)) count iv coh ⟨dv,trivial⟩ rows ?_
    intro c
    exact ⟨(fit c).1,(planField_deliver p key x inputs c d).mp (fit c).2⟩
  · intro inputs d count iv dv typed
    obtain ⟨x,c,r,n,f⟩ := rec.2 inputs (.record (.cons key d .nil)) count iv ⟨dv,trivial⟩
      ((checkedField_iff s key d).mp typed)
    exact ⟨x,c,r,n,(planField_deliver p key x inputs _ d).mpr f⟩

#print axioms directPlan_exact
#print axioms producerPlan_exact
#print axioms planField_exact

end Compositional


namespace Compositional

private def receiveLeft (k : CheckPlan) : Fin k.size → Fin (k.size+1) := Application.left 1
private def receiveName (k : CheckPlan) : Fin (k.size+1) := Application.right k.size (0 : Fin 1)

private def receiveRows (k : CheckPlan) : List (Bound (Fin (k.size+1))) :=
  let d := LambdaReads.pathNeed k.path (.param (receiveName k) : Ty (Fin (k.size+1)) .demand)
  let r := k.rows.map (Application.mapBound (receiveLeft k))
  match k.sink with
  | .direct _ => r
  | .produced p => .accepts (Application.rename (receiveLeft k) p) d :: r

private def receiveNeeds (k : CheckPlan) : Needs (k.size+1) :=
  let d := LambdaReads.pathNeed k.path (.param (receiveName k) : Ty (Fin (k.size+1)) .demand)
  let n := renameNeeds (receiveLeft k) k.needs
  match k.sink with
  | .direct i => (i,d)::n
  | .produced _ => n

private abbrev fillPlan (k : CheckPlan) : CheckedResult :=
  ⟨k.size+1,receiveRows k,.param (receiveName k),receiveNeeds k⟩

private theorem receive_split (k : CheckPlan) (x : Assignment (k.size+1))
    (c : CastTable) (inputs : List Demand) :
    Rows x (receiveRows k) ∧ checkNeeds c inputs x (receiveNeeds k) ↔
      Rows (via (receiveLeft k) x) k.rows ∧
      checkNeeds c inputs (via (receiveLeft k) x) k.needs ∧
      k.deliver (via (receiveLeft k) x) inputs c (x .demand (receiveName k)) := by
  cases kind : k.sink with
  | direct i =>
    simp only [receiveRows,receiveNeeds,CheckPlan.deliver,kind,via_rows,checkNeeds,
      LambdaReads.pathNeed_subst,Ty.subst,checkNeeds_via]
    exact ⟨fun ⟨r,d,n⟩ => ⟨r,n,d⟩,fun ⟨r,n,d⟩ => ⟨r,d,n⟩⟩
  | produced p =>
    simp only [receiveRows,receiveNeeds,CheckPlan.deliver,kind,rows_cons,via_rows,
      checkNeeds_via,Centers.Holds,Application.subst_rename,LambdaReads.pathNeed_subst,Ty.subst]
    exact ⟨fun ⟨⟨d,r⟩,n⟩ => ⟨r,n,d⟩,fun ⟨r,n,d⟩ => ⟨⟨d,r⟩,n⟩⟩

private theorem fillPlan_exact {depth : Nat} {E : List EnumDecl} {Γ : List Binding}
    {e : Expr} {k : CheckPlan} (ok : PlanExact depth E Γ e k) :
    CheckedExact depth E Γ e (fillPlan k) := by
  constructor
  · intro inputs x count iv coh rows cv needs
    let y := via (receiveLeft k) x
    let d := x .demand (receiveName k)
    have checks (c : CastTable) := (receive_split k x c inputs).mp ⟨rows,needs c⟩
    exact ok.1 inputs y d count iv (via_coherent _ _ coh) cv (checks CastTable.empty).1
      (fun c => (checks c).2)
  · intro inputs d count iv dv typed
    obtain ⟨old,oc,rows,needs,delivered⟩ := ok.2 inputs d count iv dv typed
    let x : Assignment (k.size+1) := LambdaReads.joined old (onlyDemand d)
    have left : via (receiveLeft k) x = old := joined_left _ _
    have right : x .demand (receiveName k) = d := LambdaReads.joined_right old (onlyDemand d) .demand 0
    have valid : Coherent (onlyDemand d) := fun _ => ⟨dv,trivial,positive_any d⟩
    have check := (receive_split k x CastTable.empty inputs).mpr (by rw [left,right]; exact ⟨rows,needs,delivered⟩)
    exact ⟨x,LambdaReads.joined_coherent _ _ oc valid,check.1,check.2,right⟩

private def PlanScope (depth : Nat) (k : CheckPlan) : Prop :=
  NeedScope depth k.needs ∧ match k.sink with | .direct i => i < depth | .produced _ => True

private theorem fillPlan_scope {depth : Nat} {k : CheckPlan} (good : PlanScope depth k) :
    NeedScope depth (fillPlan k).needs := by
  have old := scope_rename depth (receiveLeft k) k.needs good.1
  cases h : k.sink with
  | produced v => simpa only [fillPlan,receiveNeeds,h] using old
  | direct i =>
    have small : i < depth := by simpa only [h] using good.2
    simp only [fillPlan,receiveNeeds,h]
    intro d mem
    rcases List.mem_cons.mp mem with rfl | there
    · exact small
    · exact old d there

#print axioms receive_split
#print axioms fillPlan_exact
#print axioms fillPlan_scope

end Compositional


namespace Compositional

private def scopedField (r : ScopedResult) (key : Nat) : ScopedResult :=
  ⟨field r.packet key,renameNeeds (Application.left 1) r.demands⟩

private theorem scopedField_rows (r : ScopedResult) (key : Nat)
    (x : Assignment (r.packet.parameters+1)) :
    Rows x (field r.packet key).bounds ↔
      Subtype (r.packet.body.subst (via (Application.left 1) x))
        (.record (.cons key (x .producer (fieldName r.packet)) .nil)) ∧
      Rows (via (Application.left 1) x) r.packet.bounds := by
  simp only [field, rows_cons, via_rows, Centers.Holds, Ty.subst,RecordTy.subst,Application.subst_rename]
  rfl

private theorem scopedField_exact {depth : Nat} {E : List EnumDecl} {Γ : List Binding} {s : Expr}
    {p : ScopedResult} (key : Nat) (before : ScopedExact depth E Γ s p) :
    ScopedExact depth E Γ (.field s key) (scopedField p key) := by
  constructor
  · intro inputs x count iv coh rows _ needs
    change Assignment (p.packet.parameters+1) at x
    obtain ⟨sub,r⟩ := (scopedField_rows p key x).mp rows
    have source := before.1 inputs (via (Application.left 1) x) count iv
      (via_coherent _ _ coh) r sub.1 (fun c => (checkNeeds_via c inputs _ x _).mp (needs c))
    exact .field (.subsume source sub)
  · intro inputs t count iv typed
    obtain ⟨leaf,src,post⟩ := LambdaReads.projection_base typed s key rfl
    obtain ⟨old,oc,rows,needs,sub⟩ :=
      before.2 inputs (.record (.cons key leaf .nil)) count iv src
    let x : Assignment (p.packet.parameters+1) := LambdaReads.joined old (oneValue leaf)
    have left : via (Application.left 1) x = old := joined_left _ _
    have right : x .producer (fieldName p.packet) = leaf := LambdaReads.joined_right old (oneValue leaf) .producer 0
    refine ⟨x,LambdaReads.joined_coherent _ _ oc (oneValue_coh leaf sub.2.1.1),?_,?_,?_⟩
    · apply (scopedField_rows p key x).mpr
      rw [left,right]
      exact ⟨sub,rows⟩
    · apply (checkNeeds_via CastTable.empty inputs _ x _).mpr
      rwa [left]
    · change Subtype (x .producer (fieldName p.packet)) t
      rw [right]
      exact post.elim (fun eq => eq ▸ subRefl leaf sub.2.1.1) id

#print axioms scopedField_exact

end Compositional


namespace Compositional

private structure ScopedFields where
  row : FieldRows
  needs : Needs row.names

private def scopedEmpty : ScopedFields := ⟨emptyFields,[]⟩

private def scopedCons (key : Nat) (h : ScopedResult) (t : ScopedFields) : ScopedFields :=
  ⟨addField key h.packet t.row,
    renameNeeds (Application.left t.row.names) h.demands ++
      renameNeeds (Application.right h.packet.parameters) t.needs⟩

private def scopedRecord (r : ScopedFields) : ScopedResult := ⟨finalRecord r.row,r.needs⟩

private def ScopedFieldsExact (depth : Nat) (E : List EnumDecl) (Γ : List Binding)
    (fs : List (Nat × Expr)) (r : ScopedFields) : Prop :=
  (∀ inputs (x : Assignment r.row.names), inputs.length = depth → ValidInputs inputs → Coherent x →
    Rows x r.row.bounds → (r.row.fields.subst x).Valid →
    (∀ c, checkNeeds c inputs x r.needs) →
    FieldsTyping E (locals inputs Γ) fs (r.row.fields.subst x)) ∧
  (∀ inputs ts, inputs.length = depth → ValidInputs inputs →
    FieldsTyping E (locals inputs Γ) fs ts →
    ∃ x : Assignment r.row.names, Coherent x ∧ Rows x r.row.bounds ∧
      checkNeeds CastTable.empty inputs x r.needs ∧ LambdaReads.FieldsBelow (r.row.fields.subst x) ts)

private theorem scopedEmpty_exact (depth : Nat) (E : List EnumDecl) (Γ : List Binding) :
    ScopedFieldsExact depth E Γ [] scopedEmpty := by
  constructor
  · intros
    exact .nil
  · intro inputs ts count iv typed
    cases typed
    exact ⟨(fun _ i => Fin.elim0 i),(fun i => Fin.elim0 i),
      (fun _ h => (List.not_mem_nil h).elim),trivial,.nil⟩

private theorem scopedCons_bounds (key : Nat) (h : ScopedResult) (t : ScopedFields)
    (x : Assignment (h.packet.parameters+t.row.names)) :
    Rows x (scopedCons key h t).row.bounds ↔
      Rows (via (Application.left t.row.names) x) h.packet.bounds ∧
        Rows (via (Application.right h.packet.parameters) x) t.row.bounds := by
  simp only [scopedCons,addField,rows_append,via_rows]

private theorem scopedCons_needs (c : CastTable) (inputs : List Demand) (key : Nat)
    (h : ScopedResult) (t : ScopedFields) (x : Assignment (h.packet.parameters+t.row.names)) :
    checkNeeds c inputs x (scopedCons key h t).needs ↔
      checkNeeds c inputs (via (Application.left t.row.names) x) h.demands ∧
        checkNeeds c inputs (via (Application.right h.packet.parameters) x) t.needs := by
  simp only [scopedCons,checkNeeds_append,checkNeeds_via]

private theorem scopedCons_fields (key : Nat) (h : ScopedResult) (t : ScopedFields)
    (x : Assignment (h.packet.parameters+t.row.names)) :
    (scopedCons key h t).row.fields.subst x =
      .cons key (h.packet.body.subst (via (Application.left t.row.names) x))
        (t.row.fields.subst (via (Application.right h.packet.parameters) x)) := by
  simp only [scopedCons,addField,RecordTy.subst,Application.subst_rename,LambdaReads.subst_renameFields]
  rfl

private theorem scopedCons_exact {depth : Nat} {E : List EnumDecl} {Γ : List Binding}
    {e : Expr} {fs : List (Nat × Expr)} {h : ScopedResult} {t : ScopedFields}
    (key : Nat) (first : ScopedExact depth E Γ e h)
    (rest : ScopedFieldsExact depth E Γ fs t) :
    ScopedFieldsExact depth E Γ ((key,e)::fs) (scopedCons key h t) := by
  constructor
  · intro inputs x count iv coh rows able needs
    change Assignment (h.packet.parameters+t.row.names) at x
    have form := scopedCons_fields key h t x
    have ok := Eq.mp (congrArg (fun f : RecordTy Empty .producer => f.Valid) form) able
    obtain ⟨lr,rr⟩ := (scopedCons_bounds key h t x).mp rows
    have common (c : CastTable) := (scopedCons_needs c inputs key h t x).mp (needs c)
    have got := FieldsTyping.cons (label := key)
      (first.1 inputs _ count iv (via_coherent _ _ coh) lr ok.1 (fun c => (common c).1))
      (rest.1 inputs _ count iv (via_coherent _ _ coh) rr ok.2 (fun c => (common c).2))
    exact Eq.mp (congrArg (FieldsTyping E (locals inputs Γ) ((key,e)::fs)) form.symm) got
  · intro inputs ts count iv typed
    cases typed with
    | cons hd tl =>
      obtain ⟨left,lc,lr,ln,lb⟩ := first.2 inputs _ count iv hd
      obtain ⟨right,rc,rr,rn,rb⟩ := rest.2 inputs _ count iv tl
      let x : Assignment (h.packet.parameters+t.row.names) := LambdaReads.joined left right
      refine ⟨x,LambdaReads.joined_coherent _ _ lc rc,?_,?_,?_⟩
      · apply (scopedCons_bounds key h t x).mpr
        rw [joined_left,joined_right]
        exact ⟨lr,rr⟩
      · apply (scopedCons_needs CastTable.empty inputs key h t x).mpr
        rw [joined_left,joined_right]
        exact ⟨ln,rn⟩
      · have result := (LambdaReads.FieldsBelow.cons (key := key) lb rb)
        have takes : t.row.fields.subst (via (Application.right h.packet.parameters) x) =
            t.row.fields.subst right := congrArg (fun a => t.row.fields.subst a) (joined_right left right)
        have gives : h.packet.body.subst (via (Application.left t.row.names) x) =
            h.packet.body.subst left := congrArg (fun a => h.packet.body.subst a) (joined_left left right)
        have sub :
            (RecordTy.cons key (h.packet.body.subst (via (Application.left t.row.names) x))
              (t.row.fields.subst (via (Application.right h.packet.parameters) x))) =
              .cons key (h.packet.body.subst left) (t.row.fields.subst right) := by
          rw [gives,takes]
        have eq := (scopedCons_fields key h t x).trans sub
        exact eq.symm ▸ result

private theorem scopedRecord_exact {depth : Nat} {E : List EnumDecl} {Γ : List Binding}
    {fs : List (Nat × Expr)} {r : ScopedFields} (fields : ScopedFieldsExact depth E Γ fs r) :
    ScopedExact depth E Γ (.record fs) (scopedRecord r) := by
  constructor
  · intro inputs x count iv coh rows valid needs
    exact .record (fields.1 inputs x count iv coh rows valid needs)
  · intro inputs target count iv typed
    obtain ⟨raw,got,last⟩ := LambdaReads.record_base typed fs rfl
    obtain ⟨x,c,r,needs,below⟩ := fields.2 inputs raw count iv got
    exact ⟨x,c,r,needs,last.elim (fun eq => eq ▸ below.subtype) (subTrans below.subtype)⟩

private theorem record_recover (E : List EnumDecl) (Γ : List Binding) (fs : List (Nat × Expr)) :
    recoverProducer E Γ (.record fs) := by
  intro d typed
  cases typed with
  | check v fit => exact ⟨_,v,fit⟩

#print axioms scopedCons_exact
#print axioms scopedRecord_exact

end Compositional


namespace Compositional

private def namedScoped (s : Signature) : ScopedResult := ⟨signatureScheme s,[]⟩

private def DeclLower (what : Expr) (s : Signature) (e : Expr)
    {p : Polarity} (t : Ty Empty p) : Prop :=
  match p with
  | .producer => e = what → ∃ u, s.Instance u ∧ Subtype u t
  | .demand => True

private theorem signature_var_lower {E : List EnumDecl} {Γ : List Binding}
    {e : Expr} {p : Polarity} {t : Ty Empty p}
    (typed : LocalTyping E Γ e t) (i : Nat) (s : Signature) :
    Γ[i]? = some (.signature s) → DeclLower (.var i) s e t := by
  induction typed using LocalTyping.rec (motive_2 := fun _ {_} _ _ => True)
    (motive_3 := fun _ _ _ _ => True) (motive_4 := fun _ _ _ _ _ => True)
  all_goals try (intros; exact True.intro)
  case var p Γ j b value found inst _ =>
    intro want
    cases p
    · intro eq
      cases Expr.var.inj eq
      cases Option.some.inj (found.symm.trans want)
      cases inst with
      | signature one => exact ⟨_,one,subRefl _ one.1⟩
    · trivial
  case subsume _ _ _ _ _ sub ih =>
    intro hit eq
    obtain ⟨a,v,b⟩ := ih hit eq
    exact ⟨a,v,subTrans b sub⟩
  all_goals
    first
    | (intro _ h; cases h)
    | (intro _; unfold DeclLower; split <;> first | trivial | (intro h; cases h))

private theorem constructor_lower {E : List EnumDecl} {Γ : List Binding} {e : Expr}
    {p : Polarity} {t : Ty Empty p} (typed : LocalTyping E Γ e t)
    (family tag : Nat) (decl : EnumDecl) (args : List (AnnotationTy (Fin decl.modes.length)))
    (atFamily : E[family]? = some decl) (atTag : decl.constructors[tag]? = some args) :
    DeclLower (.ctor family tag) (decl.signature family args) e t := by
  induction typed using LocalTyping.rec (motive_2 := fun _ {_} _ _ => True)
    (motive_3 := fun _ _ _ _ => True) (motive_4 := fun _ _ _ _ _ => True)
  all_goals try (intros; exact True.intro)
  case ctor _ f k dec as value lookup openTag instance_ =>
    intro eq
    obtain ⟨sameF,sameK⟩ := Expr.ctor.inj eq
    subst f k
    cases Option.some.inj (lookup.symm.trans atFamily)
    cases Option.some.inj (openTag.symm.trans atTag)
    exact ⟨_,instance_,subRefl _ instance_.1⟩
  case subsume _ _ _ _ _ sub ih =>
    intro eq
    obtain ⟨a,v,b⟩ := ih eq
    exact ⟨a,v,subTrans b sub⟩
  all_goals
    first
    | (intro h; cases h)
    | (unfold DeclLower; split <;> first | trivial | (intro h; cases h))

private theorem signature_at_exact {depth : Nat} {E : List EnumDecl} {Γ : List Binding}
    (i : Nat) (sig : Signature)
    (found : ∀ inputs : List Demand, inputs.length = depth →
      (locals inputs Γ)[i]? = some (.signature sig)) :
    ScopedExact depth E Γ (.var i) (namedScoped sig) := by
  constructor
  · intro inputs x count iv coh rows valid _
    exact .var (found inputs count) (.signature (instance_write _ x coh rows valid))
  · intro inputs t count iv typed
    obtain ⟨u,one,lower⟩ := signature_var_lower typed i sig (found inputs count) rfl
    obtain ⟨x,c,r,valid,eq⟩ := instance_read (signatureScheme sig) one
    exact ⟨x,c,r,trivial,eq.symm ▸ lower⟩

private theorem signature_at_recover {E : List EnumDecl} {ctx : List Binding}
    {i : Nat} {s : Signature} (only : ctx[i]? = some (.signature s)) :
    recoverProducer E ctx (.var i) := by
  intro d typed
  cases typed with
  | check v fit => exact ⟨_,v,fit⟩
  | var hit read =>
    cases Option.some.inj (hit.symm.trans only)
    cases read

private theorem constructor_exact {depth : Nat} {E : List EnumDecl} {Γ : List Binding}
    (family tag : Nat) (decl : EnumDecl) (args : List (AnnotationTy (Fin decl.modes.length)))
    (atFamily : E[family]? = some decl) (atTag : decl.constructors[tag]? = some args) :
    ScopedExact depth E Γ (.ctor family tag) (namedScoped (decl.signature family args)) := by
  constructor
  · intro inputs x count iv coh rows valid _
    exact .ctor atFamily atTag (instance_write _ x coh rows valid)
  · intro inputs t count iv typed
    obtain ⟨u,one,lower⟩ := constructor_lower typed family tag decl args atFamily atTag rfl
    obtain ⟨x,c,r,v,eq⟩ := instance_read (signatureScheme _) one
    exact ⟨x,c,r,trivial,eq.symm ▸ lower⟩

private theorem constructor_recover (E : List EnumDecl) (Γ : List Binding) (f k : Nat) :
    recoverProducer E Γ (.ctor f k) := by
  intro d h
  cases h with
  | check v fit => exact ⟨_,v,fit⟩

private theorem external_lookup (env : Env) (inputs : List Demand) (i depth : Nat)
    (count : inputs.length = depth) (notBound : ¬ i < depth) (chosen : Signature)
    (pick : env.locals[i-depth]? = some chosen) :
    (locals inputs (env.locals.map Binding.signature))[i]? = some (.signature chosen) := by
  have len : (inputs.map Binding.parameter).length = depth := by simpa only [List.length_map] using count
  rw [locals,List.getElem?_append_right (by rw [len]; exact Nat.le_of_not_gt notBound),
    len,List.getElem?_map,pick]
  rfl

#print axioms signature_at_exact
#print axioms constructor_exact
#print axioms external_lookup

end Compositional


namespace Compositional

mutual
  /-- A single producer/check fold. The field check wraps a requested type
  instead of trying to synthesize a positive approximation of it. -/
  private def unified (env : Env) (depth : Nat) (e : Expr) : Option (ScopedResult × CheckPlan) :=
    match e with
    | .var i =>
      if i < depth then some (paramValue i [],directPlan i) else
        (env.locals[i-depth]?).map fun sig =>
          let r := namedScoped sig
          (r,producerPlan r)
    | .lit v =>
      let r := litScoped v
      some (r,producerPlan r)
    | .ctor f k => do
      let decl ← env.enums[f]?
      let args ← decl.constructors[k]?
      let r := namedScoped (decl.signature f args)
      pure (r,producerPlan r)
    | .lam body => do
      let (r,_) ← unified env (depth+1) body
      let r := abstract r
      pure (r,producerPlan r)
    | .app fn arg => do
      let (f,_) ← unified env depth fn
      let (_,a) ← unified env depth arg
      let r := scopedApp f (fillPlan a)
      pure (r,producerPlan r)
    | .field src key => do
      let (r,k) ← unified env depth src
      pure (scopedField r key,planField k key)
    | .record fs => do
      let r ← unifiedFields env depth fs
      let p := scopedRecord r
      pure (p,producerPlan p)
    | _ => none
  termination_by structural e

  private def unifiedFields (env : Env) (depth : Nat) (fs : List (Nat × Expr)) :
      Option ScopedFields :=
    match fs with
    | [] => some scopedEmpty
    | (key,e)::rest => do
      let (p,_) ← unified env depth e
      let tail ← unifiedFields env depth rest
      pure (scopedCons key p tail)
  termination_by structural fs
end

private def UnifiedInvariant (env : Env) (depth : Nat) (e : Expr)
    (p : ScopedResult) (k : CheckPlan) : Prop :=
  ScopedExact depth env.enums (env.locals.map Binding.signature) e p ∧
  PlanExact depth env.enums (env.locals.map Binding.signature) e k ∧
  NeedScope depth p.demands ∧ PlanScope depth k

private def UnifiedFieldsInvariant (env : Env) (depth : Nat) (fs : List (Nat × Expr))
    (p : ScopedFields) : Prop :=
  ScopedFieldsExact depth env.enums (env.locals.map Binding.signature) fs p ∧ NeedScope depth p.needs

private theorem producerPlan_scope {depth : Nat} {p : ScopedResult} (ok : NeedScope depth p.demands) :
    PlanScope depth (producerPlan p) := ⟨ok,trivial⟩

private theorem scopePlanField {depth : Nat} {k : CheckPlan} (key : Nat) (ok : PlanScope depth k) :
    PlanScope depth (planField k key) := by
  rcases k with ⟨n,rows,needs,path,sink⟩
  cases sink <;> exact ⟨ok.1,ok.2⟩

private theorem not_needed {n d : Nat} : NeedScope d ([] : Needs n) :=
  fun _ mem => (List.not_mem_nil mem).elim

mutual
  private theorem unified_exact (env : Env) (e : Expr) (depth : Nat)
      {p : ScopedResult} {k : CheckPlan} (r : unified env depth e = some (p,k)) :
      UnifiedInvariant env depth e p k := by
    cases e with
    | var i =>
      by_cases b : i < depth
      · have eq : (paramValue i [],directPlan i) = (p,k) :=
          Option.some.inj (by simpa [unified,b] using r)
        cases eq
        refine ⟨paramValue_exact i [] b,directPlan_exact i b,?_,⟨not_needed,b⟩⟩
        intro x hit
        cases List.mem_singleton.mp hit
        exact b
      · cases h : env.locals[i-depth]? with
        | none => simp [unified,b,h] at r
        | some s =>
          have eq : (namedScoped s,producerPlan (namedScoped s)) = (p,k) :=
            Option.some.inj (by simpa [unified,b,h] using r)
          cases eq
          have getter : ∀ inputs : List Demand, inputs.length = depth →
              (locals inputs (env.locals.map Binding.signature))[i]? = some (.signature s) :=
            fun ls c => external_lookup env ls i depth c b s h
          have f := signature_at_exact (E := env.enums) i s getter
          have can (ins : List Demand) (count : ins.length = depth) := signature_at_recover (E := env.enums) (getter ins count)
          -- Only contexts at the given depth are part of PlanExact.
          exact ⟨f,producerPlan_exact_at f can,not_needed,producerPlan_scope not_needed⟩
    | lit v =>
      have eq : (litScoped v,producerPlan (litScoped v)) = (p,k) := Option.some.inj r
      cases eq
      have f := litScoped_exact depth env.enums (env.locals.map Binding.signature) v
      exact ⟨f,producerPlan_exact f (fun inputs => literal_recover _ _ _),
        not_needed,producerPlan_scope not_needed⟩
    | ctor f tag =>
      cases got : env.enums[f]? with
      | none => simp [unified,got] at r
      | some decl =>
        cases atTag : decl.constructors[tag]? with
        | none => simp [unified,got,atTag] at r
        | some args =>
          have eq : (namedScoped (decl.signature f args),producerPlan (namedScoped (decl.signature f args))) = (p,k) :=
            Option.some.inj (by simpa [unified,got,atTag] using r)
          cases eq
          have h := constructor_exact (E := env.enums) (Γ := env.locals.map Binding.signature)
            (depth := depth) f tag decl args got atTag
          exact ⟨h,producerPlan_exact h (fun _ => constructor_recover _ _ f tag),
            not_needed,producerPlan_scope not_needed⟩
    | lam body =>
      cases h : unified env (depth+1) body with
      | none => simp [unified,h] at r
      | some pair =>
        obtain ⟨a,z⟩ := pair
        have eq : (abstract a,producerPlan (abstract a)) = (p,k) :=
          Option.some.inj (by simpa [unified,h] using r)
        cases eq
        have ih := unified_exact env body (depth+1) h
        have f := abstract_exact ih.1
        have b := scope_outside depth a.demands ih.2.2.1
        exact ⟨f,producerPlan_exact f (fun _ => lambda_recover _ _ _),b,producerPlan_scope b⟩
    | app fn arg =>
      cases h : unified env depth fn with
      | none => simp [unified,h] at r
      | some first =>
        cases j : unified env depth arg with
        | none => simp [unified,h,j] at r
        | some last =>
          obtain ⟨f,fc⟩ := first
          obtain ⟨a,ac⟩ := last
          have eq : (scopedApp f (fillPlan ac),producerPlan (scopedApp f (fillPlan ac))) = (p,k) :=
            Option.some.inj (by simpa [unified,h,j] using r)
          cases eq
          let out := scopedApp f (fillPlan ac)
          have fH := unified_exact env fn depth h
          have aH := unified_exact env arg depth j
          have app := scopedApp_exact fH.1 (fillPlan_exact aH.2.1)
          have b : NeedScope depth out.demands :=
            scope_mem_app (scope_rename depth _ _ fH.2.2.1)
              (scope_rename depth _ _ (fillPlan_scope aH.2.2.2))
          exact ⟨app,producerPlan_exact app (fun _ => application_recover _ _ _ _),b,producerPlan_scope b⟩
    | field src key =>
      cases h : unified env depth src with
      | none => simp [unified,h] at r
      | some first =>
        obtain ⟨a,ac⟩ := first
        have eq : (scopedField a key,planField ac key) = (p,k) :=
          Option.some.inj (by simpa [unified,h] using r)
        cases eq
        have ih := unified_exact env src depth h
        exact ⟨scopedField_exact key ih.1,planField_exact key ih.2.1,
          scope_rename depth _ _ ih.2.2.1,scopePlanField key ih.2.2.2⟩
    | record fs =>
      cases h : unifiedFields env depth fs with
      | none => simp [unified,h] at r
      | some a =>
        have eq : (scopedRecord a,producerPlan (scopedRecord a)) = (p,k) :=
          Option.some.inj (by simpa [unified,h] using r)
        cases eq
        have ih := unifiedFields_exact env fs depth h
        have rr := scopedRecord_exact ih.1
        exact ⟨rr,producerPlan_exact rr (fun _ => record_recover _ _ _),ih.2,producerPlan_scope ih.2⟩
    | _ => simp [unified] at r
  termination_by structural e

  private theorem unifiedFields_exact (env : Env) (fs : List (Nat × Expr)) (depth : Nat)
      {r : ScopedFields} (hit : unifiedFields env depth fs = some r) :
      UnifiedFieldsInvariant env depth fs r := by
    cases fs with
    | nil =>
      have eq : scopedEmpty = r := Option.some.inj hit
      cases eq
      exact ⟨scopedEmpty_exact _ _ _,not_needed⟩
    | cons hd tail =>
      obtain ⟨key,e⟩ := hd
      cases f : unified env depth e with
      | none => simp [unifiedFields,f] at hit
      | some head =>
        cases g : unifiedFields env depth tail with
        | none => simp [unifiedFields,f,g] at hit
        | some t =>
          obtain ⟨h,k⟩ := head
          have eq : scopedCons key h t = r := Option.some.inj (by simpa [unifiedFields,f,g] using hit)
          cases eq
          have hE := unified_exact env e depth f
          have tE := unifiedFields_exact env tail depth g
          exact ⟨scopedCons_exact key hE.1 tE.1,
            scope_mem_app (scope_rename depth _ _ hE.2.2.1) (scope_rename depth _ _ tE.2)⟩
  termination_by structural fs
end

/-- No new accepting edge in infer: partial emission in the currently
verified grammar, before solving the resulting finite scheme. -/
def emitUnified (env : Env) (e : Expr) : Option Scheme :=
  (unified env 0 e).map fun p => p.1.packet

theorem emitUnified_exact (env : Env) (e : Expr) (s : Scheme)
    (emits : emitUnified env e = some s) (t : MonoTy) :
    Typing env e t ↔ ∃ u, s.Instance u ∧ Subtype u t := by
  obtain ⟨⟨p,k⟩,got,eq⟩ := Option.map_eq_some_iff.mp emits
  change p.packet = s at eq
  subst s
  have h := unified_exact env e 0 got
  have none : p.demands = [] := by
    cases a : p.demands with
    | nil => rfl
    | cons b r =>
      have bad := h.2.2.1 b (by rw [a]; exact .head _)
      exact (Nat.not_lt_zero _ bad).elim
  have iv : ValidInputs [] := fun _ false => (List.not_mem_nil false).elim
  constructor
  · intro typed
    obtain ⟨x,c,rows,_,lower⟩ := h.1.2 [] t rfl iv typed
    exact ⟨_,instance_write _ x c rows lower.1,lower⟩
  · rintro ⟨u,inst,below⟩
    obtain ⟨x,c,rows,valid,rfl⟩ := instance_read _ inst
    exact .subsume (h.1.1 [] x rfl iv c rows valid (fun _ => by rw [none]; trivial)) below

#print axioms emitUnified
#print axioms emitUnified_exact

end Compositional


namespace Compositional

mutual
  /-- Resolved trees using all pure expression constructors except the
  two remaining local-binding forms, let and case. -/
  inductive UnifiedSyntax (env : Env) : Nat → Expr → Prop where
    | localVar {depth index : Nat} : index < depth → UnifiedSyntax env depth (.var index)
    | signatureVar {depth index : Nat} {s : Signature} :
        ¬ index < depth → env.locals[index-depth]? = some s → UnifiedSyntax env depth (.var index)
    | lit (depth : Nat) (lit : Literal) : UnifiedSyntax env depth (.lit lit)
    | ctor {depth f tag : Nat} {decl : EnumDecl} {args} :
        env.enums[f]? = some decl → decl.constructors[tag]? = some args →
        UnifiedSyntax env depth (.ctor f tag)
    | lam {depth : Nat} {body : Expr} : UnifiedSyntax env (depth+1) body →
        UnifiedSyntax env depth (.lam body)
    | app {depth : Nat} {fn arg : Expr} : UnifiedSyntax env depth fn → UnifiedSyntax env depth arg →
        UnifiedSyntax env depth (.app fn arg)
    | field {depth : Nat} {src : Expr} (key : Nat) : UnifiedSyntax env depth src →
        UnifiedSyntax env depth (.field src key)
    | record {depth : Nat} {fs : List (Nat × Expr)} : UnifiedFieldsSyntax env depth fs →
        UnifiedSyntax env depth (.record fs)

  inductive UnifiedFieldsSyntax (env : Env) : Nat → List (Nat × Expr) → Prop where
    | nil (depth : Nat) : UnifiedFieldsSyntax env depth []
    | cons {depth : Nat} {e : Expr} {tail : List (Nat × Expr)} (key : Nat) :
        UnifiedSyntax env depth e → UnifiedFieldsSyntax env depth tail →
        UnifiedFieldsSyntax env depth ((key,e)::tail)
end

private theorem unified_covers {env : Env} {d : Nat} {e : Expr}
    (f : UnifiedSyntax env d e) : ∃ r, unified env d e = some r := by
  induction f using UnifiedSyntax.rec
    (motive_2 := fun d fs _ => ∃ r, unifiedFields env d fs = some r)
  case localVar depth index within =>
    exact ⟨(paramValue index [],directPlan index),by simp [unified,within]⟩
  case signatureVar depth index s outer atIndex =>
    exact ⟨(namedScoped s,producerPlan (namedScoped s)),by simp [unified,outer,atIndex]⟩
  case lit depth lit => exact ⟨_,rfl⟩
  case ctor depth f k decl args atFamily atTag =>
    let r := namedScoped (decl.signature f args)
    exact ⟨(r,producerPlan r),by simp [unified,atFamily,atTag,r]⟩
  case lam _ _ _ ih =>
    obtain ⟨⟨r,k⟩,got⟩ := ih
    exact ⟨(abstract r,producerPlan (abstract r)),by simp [unified,got]⟩
  case app _ _ _ _ _ f a =>
    obtain ⟨⟨f,fc⟩,hf⟩ := f
    obtain ⟨⟨a,ac⟩,ha⟩ := a
    let r := scopedApp f (fillPlan ac)
    exact ⟨(r,producerPlan r),by simp [unified,hf,ha,r]⟩
  case field _ _ key _ ih =>
    obtain ⟨⟨r,k⟩,got⟩ := ih
    exact ⟨(scopedField r key,planField k key),by simp [unified,got]⟩
  case record _ _ _ ih =>
    obtain ⟨f,h⟩ := ih
    exact ⟨(scopedRecord f,producerPlan (scopedRecord f)),by simp [unified,h]⟩
  case nil => exact ⟨scopedEmpty,rfl⟩
  case cons _ _ _ key _ _ ih it =>
    obtain ⟨⟨p,k⟩,head⟩ := ih
    obtain ⟨t,tail⟩ := it
    exact ⟨scopedCons key p t,by simp [unifiedFields,head,tail]⟩

theorem emitUnified_covers {env : Env} {e : Expr} (f : UnifiedSyntax env 0 e) :
    ∃ s, emitUnified env e = some s := by
  obtain ⟨⟨r,k⟩,emits⟩ := unified_covers f
  exact ⟨r.packet,by simp [emitUnified,emits]⟩

#print axioms emitUnified_covers

end Compositional


namespace Compositional

private def LetBranch (E : List EnumDecl) (Γ : List Binding) (rhs body : Expr)
    {p : Polarity} (t : Ty Empty p) : Prop :=
  ∃ v : MonoTy, LocalTyping E Γ rhs v ∧
    (LocalTyping E (.mono v :: Γ) body t ∨
      (rhs.isValue = true ∧ LocalTyping E (.poly rhs Γ :: Γ) body t))

private def LetForm (E : List EnumDecl) (Γ : List Binding) (e : Expr)
    {p : Polarity} (t : Ty Empty p) : Prop :=
  ∀ rhs body, e = .letE rhs body → LetBranch E Γ rhs body t

private theorem reconstruct_let {E : List EnumDecl} {Γ : List Binding}
    {rhs body : Expr} {p : Polarity} {t : Ty Empty p}
    (q : LetBranch E Γ rhs body t) : LocalTyping E Γ (.letE rhs body) t := by
  obtain ⟨v,r,h⟩ := q
  exact h.elim (.letMono r) (fun ⟨v,b⟩ => .letValue v r b)

private theorem invert_let {E : List EnumDecl} {Γ : List Binding} {e : Expr}
    {p : Polarity} {t : Ty Empty p} (typing : LocalTyping E Γ e t) :
    LetForm E Γ e t := by
  induction typing using LocalTyping.rec (motive_2 := fun _ {_} _ _ => True)
    (motive_3 := fun _ _ _ _ => True) (motive_4 := fun _ _ _ _ _ => True)
  all_goals try (intros; exact True.intro)
  case letValue _ _ rhs type body _ isValue typed expanded _ _ =>
    intro r b eq
    obtain ⟨l,h⟩ := Expr.letE.inj eq
    subst r b
    exact ⟨type,typed,.inr ⟨isValue,expanded⟩⟩
  case letMono _ _ rhs type body _ typed expanded _ _ =>
    intro r b eq
    obtain ⟨l,h⟩ := Expr.letE.inj eq
    subst r b
    exact ⟨type,typed,.inl expanded⟩
  case subsume _ _ _ _ _ sub ih =>
    intro r b eq
    obtain ⟨v,typed,whenBound⟩ := ih r b eq
    exact ⟨v,typed,whenBound.elim (fun h => .inl (.subsume h sub))
      (fun ⟨val,h⟩ => .inr ⟨val,.subsume h sub⟩)⟩
  case check _ _ _ _ _ fit ih =>
    intro r b eq
    obtain ⟨v,typed,whenBound⟩ := ih r b eq
    exact ⟨v,typed,whenBound.elim (fun h => .inl (.check h fit))
      (fun ⟨val,h⟩ => .inr ⟨val,.check h fit⟩)⟩
  all_goals intro _ _ impossible; cases impossible

/-- Both polarities normalize through a let before any solver step. The
right-hand side is a producer in both branches, while the body can check
a demand directly. The two value/mono branches have the same original RHS. -/
theorem let_typing_iff {E : List EnumDecl} {Γ : List Binding}
    (rhs body : Expr) {p : Polarity} (t : Ty Empty p) :
    LocalTyping E Γ (.letE rhs body) t ↔ LetBranch E Γ rhs body t :=
  ⟨fun proof => invert_let proof rhs body rfl,reconstruct_let⟩

#print axioms let_typing_iff

end Compositional


namespace Compositional

mutual
  private inductive BindingStep (E : List EnumDecl) : Binding → Binding → Prop where
    | keep (b : Binding) : BindingStep E b b
    | replay {r : Expr} {Γ : List Binding} {v : MonoTy} : LocalTyping E Γ r v →
        BindingStep E (.mono v) (.poly r Γ)
    | captured {r : Expr} {Γ Δ : List Binding} : ContextStep E Γ Δ →
        BindingStep E (.poly r Γ) (.poly r Δ)

  private inductive ContextStep (E : List EnumDecl) : List Binding → List Binding → Prop where
    | nil : ContextStep E [] []
    | cons {a b : Binding} {Γ Δ : List Binding} :
      BindingStep E a b → ContextStep E Γ Δ → ContextStep E (a::Γ) (b::Δ)
end

private theorem ContextStep.lookup {E : List EnumDecl} {Γ Δ : List Binding}
    (eq : ContextStep E Γ Δ) (i : Nat) {b : Binding} (read : Γ[i]? = some b) :
    ∃ b', Δ[i]? = some b' ∧ BindingStep E b b' := by
  induction eq using ContextStep.rec (motive_1 := fun _ _ _ => True) generalizing i
  all_goals try (intros; exact True.intro)
  case nil => simp at read
  case cons a b' src dst rel ctx _ ih =>
    cases i with
    | zero =>
      change some a = some b at read
      cases Option.some.inj read
      exact ⟨b',rfl,rel⟩
    | succ k => exact ih k read

private theorem ContextStep.prefix {E : List EnumDecl} {Γ Δ : List Binding}
    (eq : ContextStep E Γ Δ) (pre : List Binding) : ContextStep E (pre++Γ) (pre++Δ) := by
  induction pre with
  | nil => exact eq
  | cons b r ih => exact .cons (.keep b) ih

private theorem ContextStep.refl (E : List EnumDecl) (Γ : List Binding) : ContextStep E Γ Γ := by
  induction Γ with
  | nil => exact .nil
  | cons a r ih => exact .cons (.keep a) ih

/-- Replace a stored producer by one recheckable at that producer type.
Compatibility extends into all nested value captures, without changing
indices or asking that code evaluate in a different lexical scope. -/
private theorem typing_simulates {E : List EnumDecl} {Γ : List Binding} {e : Expr}
    {p : Polarity} {t : Ty Empty p} (typed : LocalTyping E Γ e t) :
    ∀ Δ, ContextStep E Γ Δ → LocalTyping E Δ e t := by
  induction typed using LocalTyping.rec
    (motive_2 := fun b {_} t _ => ∀ c, BindingStep E b c → BindingTyping E c t)
    (motive_3 := fun ctx fs t _ => ∀ Δ, ContextStep E ctx Δ → FieldsTyping E Δ fs t)
    (motive_4 := fun ctx input arms output _ =>
      ∀ Δ, ContextStep E ctx Δ → ArmsTyping E Δ input arms output)
  case var _ _ i _ _ reached read ih =>
    intro Δ rel
    obtain ⟨b',found,now⟩ := rel.lookup i reached
    exact .var found (ih b' now)
  case lit => intros; exact .lit
  case lam _ _ _ _ valid original ih =>
    intro Δ rel
    exact .lam valid (ih _ (.cons (.keep _) rel))
  case app _ _ _ _ _ _ _ f a =>
    intro Δ rel
    exact .app (f Δ rel) (a Δ rel)
  case letValue _ _ rhs _ _ _ val v b left right =>
    intro Δ rel
    exact .letValue val (left Δ rel) (right _ (.cons (.captured rel) rel))
  case letMono _ _ _ _ _ _ _ _ left right =>
    intro Δ rel
    exact .letMono (left Δ rel) (right _ (.cons (.keep _) rel))
  case record _ _ _ _ ih =>
    intro Δ rel
    exact .record (ih Δ rel)
  case field _ _ _ _ _ _ ih =>
    intro Δ rel
    exact .field (ih Δ rel)
  case ctor _ _ _ _ _ _ f a one =>
    intro Δ _
    exact .ctor f a one
  case caseE _ _ _ _ _ _ nonempty cover _ lhs rhs =>
    intro Δ rel
    exact .caseE (lhs Δ rel) nonempty cover (rhs Δ rel)
  case subsume _ _ _ _ _ lower ih =>
    intro Δ rel
    exact .subsume (ih Δ rel) lower
  case check _ _ _ _ _ fit ih =>
    intro Δ rel
    exact .check (ih Δ rel) fit
  case mono _ b rel =>
    cases rel with
    | keep => exact .mono
    | replay p => exact .poly p
  case parameter _ _ _ valid obs b rel =>
    cases rel
    exact .parameter valid obs
  case signature _ _ one b rel =>
    cases rel
    exact .signature one
  case poly _ _ _ _ typed ih b rel =>
    cases rel with
    | keep => exact .poly typed
    | captured pair => exact .poly (ih _ pair)
  case nil _ Δ rel =>
    exact .nil
  case cons _ _ _ _ _ _ _ _ f a Δ rel =>
    exact .cons (f Δ rel) (a Δ rel)
  case nil =>
    intro Δ rel
    exact .nil
  case cons =>
    intro Δ rel
    rename_i binds body tail ihBody ihTail
    exact .cons binds (ihBody _ (rel.prefix _)) (ihTail Δ rel)

/-- A value read using the frozen monomorphic let rule can be simulated
by the value's lexical replay, in both polarities of the body. -/
theorem value_let_promote {E : List EnumDecl} {Γ : List Binding} {r b : Expr}
    {v : MonoTy} {p : Polarity} {t : Ty Empty p}
    (source : LocalTyping E Γ r v)
    (body : LocalTyping E (.mono v::Γ) b t) :
    LocalTyping E (.poly r Γ :: Γ) b t :=
  typing_simulates body _ (.cons (.replay source) (ContextStep.refl E Γ))

theorem value_let_iff {E : List EnumDecl} {Γ : List Binding} {r b : Expr}
    {p : Polarity} {t : Ty Empty p} (isValue : r.isValue = true) :
    LocalTyping E Γ (.letE r b) t ↔
      (∃ v : MonoTy, LocalTyping E Γ r v) ∧ LocalTyping E (.poly r Γ::Γ) b t := by
  constructor
  · intro typed
    obtain ⟨v,source,alt⟩ := (let_typing_iff r b t).mp typed
    exact ⟨⟨v,source⟩,alt.elim (value_let_promote source) And.right⟩
  · rintro ⟨⟨v,source⟩,body⟩
    exact .letValue isValue source body

#print axioms value_let_promote
#print axioms value_let_iff

end Compositional


namespace Compositional

/-- A stored positive producer can be weakened separately at each use.
Each link records that the same binding's producer lies below that use. -/
private abbrev Shares (n : Nat) := List (Nat × Fin n)

private def checkShares {n : Nat} (v : List MonoTy) (x : Assignment n) (a : Shares n) : Prop :=
  ∀ z ∈ a, ∃ t, v[z.1]? = some t ∧ Subtype t (x .producer z.2)

private abbrev renameShares {n m : Nat} (f : Fin n → Fin m) (s : Shares n) : Shares m :=
  s.map fun (k,i) => (k,f i)

private theorem checkShares_via {n m : Nat} (v : List MonoTy) (f : Fin n → Fin m)
    (x : Assignment m) (s : Shares n) :
    checkShares v x (renameShares f s) ↔ checkShares v (via f x) s := by
  constructor
  · intro h z hz
    exact h _ (List.mem_map.mpr ⟨z,hz,rfl⟩)
  · intro h z hz
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hz
    exact h a ha

private theorem checkShares_append {n : Nat} (v : List MonoTy) (x : Assignment n) (a b : Shares n) :
    checkShares v x (a++b) ↔ checkShares v x a ∧ checkShares v x b := by
  constructor
  · intro h
    exact ⟨fun z m => h z (List.mem_append_left _ m),fun z m => h z (List.mem_append_right _ m)⟩
  · intro ⟨h,k⟩ z m
    exact (List.mem_append.mp m).elim (h z) (k z)

private theorem shares_nil {n : Nat} (v : List MonoTy) (x : Assignment n) :
    checkShares v x [] := fun _ h => (List.not_mem_nil h).elim

private abbrev Linked (T : Type) (size : T → Nat) := (t : T) × Shares (size t)
private abbrev LResult := Linked ScopedResult (·.packet.parameters)
private abbrev LPlan := Linked CheckPlan (·.size)
private abbrev LChecked := Linked CheckedResult (·.parameters)
private abbrev LFields := Linked ScopedFields (·.row.names)

private structure World where
  run : List Demand → List MonoTy → List Binding
  lambdas : Nat
  stored : Nat

private instance : CoeFun World (fun _ => List Demand → List MonoTy → List Binding) :=
  ⟨World.run⟩

private def ValidWorld (Γ : World) (i : List Demand) (v : List MonoTy) : Prop :=
  ValidInputs i ∧ (∀ t ∈ v, t.Valid) ∧ i.length = Γ.lambdas ∧ v.length = Γ.stored

/-- The declaration context and the two classes of outstanding obligations
are separate: lambda checks have demand polarity, and aliases share a
positive producer. Neither depends on a de Bruijn index after lookup. -/
private def EExact (E : List EnumDecl) (Γ : World) (e : Expr) (r : LResult) : Prop :=
  (∀ inputs v (x : Assignment r.1.packet.parameters), ValidWorld Γ inputs v → Coherent x →
    Rows x r.1.packet.bounds → (r.1.packet.body.subst x).Valid →
    (∀ c, checkNeeds c inputs x r.1.demands) → checkShares v x r.2 →
    LocalTyping E (Γ inputs v) e (r.1.packet.body.subst x)) ∧
  (∀ inputs v t, ValidWorld Γ inputs v → LocalTyping E (Γ inputs v) e t →
    ∃ x : Assignment r.1.packet.parameters, Coherent x ∧ Rows x r.1.packet.bounds ∧
      checkNeeds CastTable.empty inputs x r.1.demands ∧ checkShares v x r.2 ∧ Subtype (r.1.packet.body.subst x) t)

private def KExact (E : List EnumDecl) (Γ : World) (e : Expr) (r : LPlan) : Prop :=
  (∀ inputs v (x : Assignment r.1.size) (d : Demand), ValidWorld Γ inputs v → Coherent x →
    d.Valid → Rows x r.1.rows →
    (∀ c, checkNeeds c inputs x r.1.needs ∧ r.1.deliver x inputs c d) → checkShares v x r.2 →
    LocalTyping E (Γ inputs v) e d) ∧
  (∀ inputs v (d : Demand), ValidWorld Γ inputs v → d.Valid → LocalTyping E (Γ inputs v) e d →
    ∃ x : Assignment r.1.size, Coherent x ∧ Rows x r.1.rows ∧
      checkNeeds CastTable.empty inputs x r.1.needs ∧ checkShares v x r.2 ∧
      r.1.deliver x inputs CastTable.empty d)

private def CExact (E : List EnumDecl) (Γ : World) (e : Expr) (r : LChecked) : Prop :=
  (∀ inputs v (x : Assignment r.1.parameters), ValidWorld Γ inputs v → Coherent x →
    Rows x r.1.rows → (r.1.target.subst x).Valid →
    (∀ c, checkNeeds c inputs x r.1.needs) → checkShares v x r.2 →
    LocalTyping E (Γ inputs v) e (r.1.target.subst x)) ∧
  (∀ inputs v (d : Demand), ValidWorld Γ inputs v → d.Valid → LocalTyping E (Γ inputs v) e d →
    ∃ x : Assignment r.1.parameters, Coherent x ∧ Rows x r.1.rows ∧
      checkNeeds CastTable.empty inputs x r.1.needs ∧ checkShares v x r.2 ∧ r.1.target.subst x = d)

private def FExact (E : List EnumDecl) (Γ : World) (fs : List (Nat × Expr)) (r : LFields) : Prop :=
  (∀ inputs v (x : Assignment r.1.row.names), ValidWorld Γ inputs v → Coherent x →
    Rows x r.1.row.bounds → (r.1.row.fields.subst x).Valid →
    (∀ c, checkNeeds c inputs x r.1.needs) → checkShares v x r.2 →
    FieldsTyping E (Γ inputs v) fs (r.1.row.fields.subst x)) ∧
  (∀ inputs v ts, ValidWorld Γ inputs v → FieldsTyping E (Γ inputs v) fs ts →
    ∃ x : Assignment r.1.row.names, Coherent x ∧ Rows x r.1.row.bounds ∧
      checkNeeds CastTable.empty inputs x r.1.needs ∧ checkShares v x r.2 ∧
      LambdaReads.FieldsBelow (r.1.row.fields.subst x) ts)


private abbrev linkProducer (r : LResult) : LPlan := ⟨producerPlan r.1,r.2⟩
private abbrev linkFieldPlan (r : LPlan) (k : Nat) : LPlan := ⟨planField r.1 k,r.2⟩
private abbrev linkFill (r : LPlan) : LChecked :=
  ⟨fillPlan r.1,renameShares (receiveLeft r.1) r.2⟩
private abbrev linkApp (f : LResult) (a : LChecked) : LResult :=
  ⟨scopedApp f.1 a.1,renameShares (appLeft f.1 a.1) f.2 ++ renameShares (appRight f.1 a.1) a.2⟩
private abbrev linkField (r : LResult) (key : Nat) : LResult :=
  ⟨scopedField r.1 key,renameShares (Application.left 1) r.2⟩
private abbrev linkEmpty : LFields := ⟨scopedEmpty,[]⟩
private abbrev linkCons (key : Nat) (h : LResult) (t : LFields) : LFields :=
  ⟨scopedCons key h.1 t.1,renameShares (Application.left t.1.row.names) h.2 ++
      renameShares (Application.right h.1.packet.parameters) t.2⟩
private abbrev linkRecord (r : LFields) : LResult := ⟨scopedRecord r.1,r.2⟩
private abbrev linkAbstract (r : LResult) : LResult := ⟨abstract r.1,r.2⟩
private def underLambda (Γ : World) : World :=
  ⟨(fun i v => .parameter (i.headD .any) :: Γ i.tail v),Γ.lambdas+1,Γ.stored⟩

private def underMono (Γ : World) : World :=
  ⟨(fun i v => .mono (v.headD .never) :: Γ i v.tail),Γ.lambdas,Γ.stored+1⟩

private def underValue (rhs : Expr) (Γ : World) : World :=
  ⟨(fun i v => .poly rhs (Γ i v) :: Γ i v),Γ.lambdas,Γ.stored⟩

private theorem validLambda (Γ : World) (i : List Demand) (v : List MonoTy) (d : Demand)
    (iv : ValidWorld Γ i v) (dv : d.Valid) : ValidWorld (underLambda Γ) (d::i) v :=
  ⟨(fun a mem => (List.mem_cons.mp mem).elim (fun eq => eq.symm ▸ dv) (iv.1 a)),
    iv.2.1,congrArg (·+1) iv.2.2.1,iv.2.2.2⟩

private theorem validMono (Γ : World) (i : List Demand) (v : List MonoTy) (q : MonoTy)
    (iv : ValidWorld Γ i v) (qv : q.Valid) : ValidWorld (underMono Γ) i (q::v) :=
  ⟨iv.1,(fun a mem => (List.mem_cons.mp mem).elim (fun eq => eq.symm ▸ qv) (iv.2.1 a)),
    iv.2.2.1,congrArg (·+1) iv.2.2.2⟩

private theorem linkProducer_exact {E : List EnumDecl} {Γ : World} {e : Expr} {r : LResult}
    (ok : EExact E Γ e r) (recover : ∀ i v, recoverProducer E (Γ i v) e) :
    KExact E Γ e (linkProducer r) := by
  constructor
  · intro i v x d iv c dv rows packet links
    have checks := (packet CastTable.empty).2
    exact .check (ok.1 i v x iv c rows checks.1 (fun c => (packet c).1) links) checks
  · intro i v d iv dv typed
    obtain ⟨t,proof,check⟩ := recover i v d typed
    obtain ⟨x,c,r,n,sh,low⟩ := ok.2 i v t iv proof
    exact ⟨x,c,r,n,sh,low.2.2 CastTable.empty d check⟩

private theorem linkFieldPlan_exact {E : List EnumDecl} {Γ : World} {s : Expr}
    {p : LPlan} (key : Nat) (rec : KExact E Γ s p) :
    KExact E Γ (.field s key) (linkFieldPlan p key) := by
  constructor
  · intro i v x d iv coh dv rows fit links
    apply (checkedField_iff s key d).mpr
    refine rec.1 i v x (.record (.cons key d .nil)) iv coh ⟨dv,trivial⟩ rows ?_ links
    intro c
    exact ⟨(fit c).1,(planField_deliver p.1 key x i c d).mp (fit c).2⟩
  · intro i v d iv dv typed
    obtain ⟨x,c,r,n,sh,f⟩ := rec.2 i v (.record (.cons key d .nil)) iv ⟨dv,trivial⟩
      ((checkedField_iff s key d).mp typed)
    exact ⟨x,c,r,n,sh,(planField_deliver p.1 key x i _ d).mpr f⟩

private theorem linkFill_exact {E : List EnumDecl} {Γ : World}
    {e : Expr} {plan : LPlan} (ok : KExact E Γ e plan) :
    CExact E Γ e (linkFill plan) := by
  let k := plan.1
  constructor
  · intro inputs vals x iv coh rows cv needs links
    let y := via (receiveLeft k) x
    let d := x .demand (receiveName k)
    have checks (c : CastTable) := (receive_split k x c inputs).mp ⟨rows,needs c⟩
    exact ok.1 inputs vals y d iv (via_coherent _ _ coh) cv (checks CastTable.empty).1
      (fun c => (checks c).2) ((checkShares_via vals _ x _).mp links)
  · intro inputs vals d iv dv typed
    obtain ⟨old,oc,rows,needs,links,delivered⟩ := ok.2 inputs vals d iv dv typed
    let x : Assignment (k.size+1) := LambdaReads.joined old (onlyDemand d)
    have left : via (receiveLeft k) x = old := joined_left _ _
    have right : x .demand (receiveName k) = d := LambdaReads.joined_right old (onlyDemand d) .demand 0
    have valid : Coherent (onlyDemand d) := fun _ => ⟨dv,trivial,positive_any d⟩
    have check := (receive_split k x CastTable.empty inputs).mpr (by rw [left,right]; exact ⟨rows,needs,delivered⟩)
    refine ⟨x,LambdaReads.joined_coherent _ _ oc valid,check.1,check.2,?_,right⟩
    exact (checkShares_via vals _ x _).mpr (left.symm ▸ links)

private theorem linkAbstract_exact {E : List EnumDecl} {Γ : World}
    {e : Expr} {r : LResult} (exactBody : EExact E (underLambda Γ) e r) :
    EExact E Γ (.lam e) (linkAbstract r) := by
  constructor
  · intro inputs vals x iv coh rows valid outer sh
    change ((here r.1.demands).subst x).Valid ∧ (r.1.packet.body.subst x).Valid at valid
    let a := (here r.1.demands).subst x
    have reads : ∀ c, checkNeeds c (a :: inputs) x r.1.demands := fun c =>
      (checkNeeds_peel c a inputs x r.1.demands).mpr ⟨valid.1,fun _ _ h => h,outer c⟩
    have withInput := validLambda Γ inputs vals a iv valid.1
    exact .lam valid.1 (exactBody.1 (a :: inputs) vals x withInput coh rows valid.2 reads sh)
  · intro inputs vals t iv typed
    obtain ⟨d,out,dv,read,after⟩ := LambdaReads.lambda_base typed e rfl
    have withInput := validLambda Γ inputs vals d iv dv
    obtain ⟨x,coh,rows,needs,sh,sub⟩ := exactBody.2 (d :: inputs) vals out withInput read
    obtain ⟨v,g,outer⟩ := (checkNeeds_peel CastTable.empty d inputs x r.1.demands).mp needs
    have domain := Application.arrow_observation_weakening v dv sub.1 sub.1
      g (fun _ _ _ h => h)
    have codomain := IdentityLambda.arrow_result_subtype d dv sub
    have combined := subTrans domain codomain
    exact ⟨x,coh,rows,outer,sh,after.elim (fun eq => eq ▸ combined) (subTrans combined)⟩


private theorem linkApp_exact {E : List EnumDecl} {Γ : World} {fn arg : Expr}
    {f' : LResult} {a' : LChecked}
    (fExact : EExact E Γ fn f') (aExact : CExact E Γ arg a') :
    EExact E Γ (.app fn arg) (linkApp f' a') := by
  let f := f'.1
  let a := a'.1
  constructor
  · intro inputs vals x iv coh rows _ needs shares
    obtain ⟨rel,lf,ra⟩ := (appRows_split f a x).mp rows
    have aliases : checkShares vals (via (appLeft f a) x) f'.2 ∧
        checkShares vals (via (appRight f a) x) a'.2 := by
      exact ⟨(checkShares_via vals _ x _).mp ((checkShares_append vals x _ _).mp shares).1,
        (checkShares_via vals _ x _).mp ((checkShares_append vals x _ _).mp shares).2⟩
    have ff := fExact.1 inputs vals (via (appLeft f a) x) iv
      (via_coherent _ _ coh) lf rel.1 (fun c => ((appNeeds_split f a x c inputs).mp (needs c)).1) aliases.1
    have aa := aExact.1 inputs vals (via (appRight f a) x) iv
      (via_coherent _ _ coh) ra rel.2.1.1 (fun c => ((appNeeds_split f a x c inputs).mp (needs c)).2) aliases.2
    exact .app (.subsume ff rel) aa
  · intro inputs vals t iv typed
    obtain ⟨dom,out,fnTyped,argTyped,last⟩ := invert_application typed fn arg rfl
    obtain ⟨l,lc,lr,ln,ls,rel⟩ := fExact.2 inputs vals (.arrow dom out) iv fnTyped
    obtain ⟨r,rc,rr,rn,rs,target⟩ := aExact.2 inputs vals dom iv rel.2.1.1 argTyped
    let x : Assignment (appCount f a) := LambdaReads.joined (LambdaReads.joined l r) (oneValue out)
    have lx : via (appLeft f a) x = l := by
      funext p i
      change LambdaReads.joined (LambdaReads.joined l r) (oneValue out) p
        (Application.left 1 (Application.left a.parameters i)) = l p i
      rw [LambdaReads.joined_left,LambdaReads.joined_left]
    have rx : via (appRight f a) x = r := by
      funext p i
      change LambdaReads.joined (LambdaReads.joined l r) (oneValue out) p
        (Application.left 1 (Application.right f.packet.parameters i)) = r p i
      rw [LambdaReads.joined_left,LambdaReads.joined_right]
    have ox : x .producer (appOut f a) = out := by
      change LambdaReads.joined (LambdaReads.joined l r) (oneValue out) .producer
        (Application.right (f.packet.parameters+a.parameters) (0 : Fin 1)) = out
      rw [LambdaReads.joined_right]
      rfl
    refine ⟨x,LambdaReads.joined_coherent _ _ (LambdaReads.joined_coherent l r lc rc)
      (oneValue_coh out rel.2.1.2), ?_, ?_, ?_, ?_⟩
    · apply (appRows_split f a x).mpr
      rw [lx,rx,ox,target]
      exact ⟨rel,lr,rr⟩
    · apply (appNeeds_split f a x _ inputs).mpr
      rw [lx,rx]
      exact ⟨ln,rn⟩
    · apply (checkShares_append vals x _ _).mpr
      constructor
      · apply (checkShares_via vals _ x _).mpr
        rwa [lx]
      · apply (checkShares_via vals _ x _).mpr
        rwa [rx]
    · change Subtype (x .producer (appOut f a)) t
      rw [ox]
      exact last.elim (fun eq => eq ▸ subRefl out rel.2.1.2) id

private theorem linkField_exact {E : List EnumDecl} {Γ : World} {s : Expr}
    {q : LResult} (key : Nat) (before : EExact E Γ s q) :
    EExact E Γ (.field s key) (linkField q key) := by
  let p := q.1
  constructor
  · intro inputs vals x iv coh rows _ needs shares
    change Assignment (p.packet.parameters+1) at x
    obtain ⟨sub,r⟩ := (scopedField_rows p key x).mp rows
    have source := before.1 inputs vals (via (Application.left 1) x) iv
      (via_coherent _ _ coh) r sub.1 (fun c => (checkNeeds_via c inputs _ x _).mp (needs c)) ((checkShares_via vals _ x _).mp shares)
    exact .field (.subsume source sub)
  · intro inputs vals t iv typed
    obtain ⟨leaf,src,post⟩ := LambdaReads.projection_base typed s key rfl
    obtain ⟨old,oc,rows,needs,sh,sub⟩ :=
      before.2 inputs vals (.record (.cons key leaf .nil)) iv src
    let x : Assignment (p.packet.parameters+1) := LambdaReads.joined old (oneValue leaf)
    have left : via (Application.left 1) x = old := joined_left _ _
    have right : x .producer (fieldName p.packet) = leaf := LambdaReads.joined_right old (oneValue leaf) .producer 0
    refine ⟨x,LambdaReads.joined_coherent _ _ oc (oneValue_coh leaf sub.2.1.1),?_,?_,?_,?_⟩
    · apply (scopedField_rows p key x).mpr
      rw [left,right]
      exact ⟨sub,rows⟩
    · apply (checkNeeds_via CastTable.empty inputs _ x _).mpr
      rwa [left]
    · apply (checkShares_via vals _ x _).mpr
      rwa [left]
    · change Subtype (x .producer (fieldName p.packet)) t
      rw [right]
      exact post.elim (fun eq => eq ▸ subRefl leaf sub.2.1.1) id

private theorem linkCons_exact {E : List EnumDecl} {Γ : World}
    {e : Expr} {fs : List (Nat × Expr)} {a : LResult} {b : LFields}
    (key : Nat) (first : EExact E Γ e a) (rest : FExact E Γ fs b) :
    FExact E Γ ((key,e)::fs) (linkCons key a b) := by
  let h := a.1
  let t := b.1
  constructor
  · intro inputs vals x iv coh rows able needs shares
    change Assignment (h.packet.parameters+t.row.names) at x
    have form := scopedCons_fields key h t x
    have ok := Eq.mp (congrArg (fun f : RecordTy Empty .producer => f.Valid) form) able
    obtain ⟨lr,rr⟩ := (scopedCons_bounds key h t x).mp rows
    have common (c : CastTable) := (scopedCons_needs c inputs key h t x).mp (needs c)
    have aliases := (checkShares_append vals x _ _).mp shares
    have got := FieldsTyping.cons (label := key)
      (first.1 inputs vals _ iv (via_coherent _ _ coh) lr ok.1 (fun c => (common c).1) ((checkShares_via vals _ x _).mp aliases.1))
      (rest.1 inputs vals _ iv (via_coherent _ _ coh) rr ok.2 (fun c => (common c).2) ((checkShares_via vals _ x _).mp aliases.2))
    exact Eq.mp (congrArg (FieldsTyping E (Γ inputs vals) ((key,e)::fs)) form.symm) got
  · intro inputs vals ts iv typed
    cases typed with
    | cons hd tl =>
      obtain ⟨left,lc,lr,ln,ls,lb⟩ := first.2 inputs vals _ iv hd
      obtain ⟨right,rc,rr,rn,rs,rb⟩ := rest.2 inputs vals _ iv tl
      let x : Assignment (h.packet.parameters+t.row.names) := LambdaReads.joined left right
      refine ⟨x,LambdaReads.joined_coherent _ _ lc rc,?_,?_,?_,?_⟩
      · apply (scopedCons_bounds key h t x).mpr
        rw [joined_left,joined_right]
        exact ⟨lr,rr⟩
      · apply (scopedCons_needs CastTable.empty inputs key h t x).mpr
        rw [joined_left,joined_right]
        exact ⟨ln,rn⟩
      · apply (checkShares_append vals x _ _).mpr
        constructor
        · apply (checkShares_via vals _ x _).mpr
          rwa [joined_left]
        · apply (checkShares_via vals _ x _).mpr
          rwa [joined_right]
      · have result := (LambdaReads.FieldsBelow.cons (key := key) lb rb)
        have takes : t.row.fields.subst (via (Application.right h.packet.parameters) x) =
            t.row.fields.subst right := congrArg (fun a => t.row.fields.subst a) (joined_right left right)
        have gives : h.packet.body.subst (via (Application.left t.row.names) x) =
            h.packet.body.subst left := congrArg (fun a => h.packet.body.subst a) (joined_left left right)
        have sub :
            (RecordTy.cons key (h.packet.body.subst (via (Application.left t.row.names) x))
              (t.row.fields.subst (via (Application.right h.packet.parameters) x))) =
              .cons key (h.packet.body.subst left) (t.row.fields.subst right) := by
          rw [gives,takes]
        have eq := (scopedCons_fields key h t x).trans sub
        exact eq.symm ▸ result

private theorem linkRecord_exact {E : List EnumDecl} {Γ : World}
    {fs : List (Nat × Expr)} {r : LFields} (fields : FExact E Γ fs r) :
    EExact E Γ (.record fs) (linkRecord r) := by
  constructor
  · intro inputs vs x iv coh rows valid needs sh
    exact .record (fields.1 inputs vs x iv coh rows valid needs sh)
  · intro inputs vs target iv typed
    obtain ⟨raw,got,last⟩ := LambdaReads.record_base typed fs rfl
    obtain ⟨x,c,r,needs,sh,below⟩ := fields.2 inputs vs raw iv got
    exact ⟨x,c,r,needs,sh,last.elim (fun eq => eq ▸ below.subtype) (subTrans below.subtype)⟩

private theorem linkEmpty_exact (E : List EnumDecl) (Γ : World) : FExact E Γ [] linkEmpty := by
  constructor
  · intros
    exact .nil
  · intro inputs v ts iv typed
    cases typed
    exact ⟨(fun _ i => Fin.elim0 i),(fun i => Fin.elim0 i),
      (fun _ h => (List.not_mem_nil h).elim),trivial,shares_nil _ _,.nil⟩


private abbrev linkLit (z : Literal) : LResult := ⟨litScoped z,[]⟩
private abbrev linkSig (s : Signature) : LResult := ⟨namedScoped s,[]⟩
private abbrev linkParam (j : Nat) : LResult := ⟨paramValue j [],[]⟩
private abbrev linkDirect (j : Nat) : LPlan := ⟨directPlan j,[]⟩
private abbrev linkMono (j : Nat) : LResult :=
  ⟨⟨⟨1,[],.param 0⟩,[]⟩,[(j,0)]⟩

private theorem linkLit_exact (E : List EnumDecl) (Γ : World) (z : Literal) :
    EExact E Γ (.lit z) (linkLit z) := by
  constructor
  · intro i v x _ _ _ _ _ _
    have zero : (literalScheme z).body.subst x = literalType z := by cases z <;> rfl
    change LocalTyping E _ (.lit z) ((literalScheme z).body.subst x)
    rw [zero]
    exact .lit
  · intro _ _ _ _ h
    obtain ⟨a,c,r,_,eq⟩ := instance_read _ (literal_instance z)
    exact ⟨a,c,r,trivial,shares_nil _ _,eq.symm ▸ litScoped_below z h rfl⟩

private theorem linkSig_exact {E : List EnumDecl} {Γ : World}
    (i : Nat) (sig : Signature)
    (found : ∀ inputs v, (Γ inputs v)[i]? = some (.signature sig)) :
    EExact E Γ (.var i) (linkSig sig) := by
  constructor
  · intro inputs v x _ coh rows valid _ _
    exact .var (found inputs v) (.signature (instance_write _ x coh rows valid))
  · intro inputs v t _ typed
    obtain ⟨u,one,lower⟩ := signature_var_lower typed i sig (found inputs v) rfl
    obtain ⟨x,c,r,_,eq⟩ := instance_read (signatureScheme sig) one
    exact ⟨x,c,r,trivial,shares_nil _ _,eq.symm ▸ lower⟩

private theorem linkCtor_exact {E : List EnumDecl} {Γ : World}
    (family tag : Nat) (decl : EnumDecl) (args : List (AnnotationTy (Fin decl.modes.length)))
    (atFamily : E[family]? = some decl) (atTag : decl.constructors[tag]? = some args) :
    EExact E Γ (.ctor family tag) (linkSig (decl.signature family args)) := by
  constructor
  · intro _ _ x _ coh rows valid _ _
    exact .ctor atFamily atTag (instance_write _ x coh rows valid)
  · intro _ _ _ _ typed
    obtain ⟨u,one,lower⟩ := constructor_lower typed family tag decl args atFamily atTag rfl
    obtain ⟨x,c,r,_,eq⟩ := instance_read (signatureScheme _) one
    exact ⟨x,c,r,trivial,shares_nil _ _,eq.symm ▸ lower⟩

private def fallbackInput (inputs : List Demand) (j : Nat) : Demand :=
  (inputs[j]?).getD .any


private def fallbackVal (vals : List MonoTy) (j : Nat) : MonoTy :=
  (vals[j]?).getD .never

private theorem linkParam_exact {E : List EnumDecl} {Γ : World}
    (index j : Nat)
    (found : ∀ i v, (Γ i v)[index]? = some (.parameter (fallbackInput i j)))
    (inScope : j < Γ.lambdas) :
    EExact E Γ (.var index) (linkParam j) ∧ KExact E Γ (.var index) (linkDirect j) := by
  constructor
  · constructor
    · intro inputs vals x _ coherent _ valid needs _
      change (x .producer 0).Valid at valid
      have atInput (c : CastTable) := (needs c).1
      apply LocalTyping.var (found inputs vals)
      apply BindingTyping.parameter valid
      intro c
      obtain ⟨read,hit,_,h⟩ := atInput c
      have id : fallbackInput inputs j = read := by simp [fallbackInput,hit]
      rw [id]
      exact fun n q seen => h n q ((coherent 0).2.2 c n q seen)
    · intro inputs vals target iv typed
      have hj : j < inputs.length := iv.2.2.1.symm ▸ inScope
      let input := inputs[j]'hj
      have atInput : inputs[j]? = some input := List.getElem?_eq_getElem hj
      have defInput : fallbackInput inputs j = input := by simp [fallbackInput,atInput]
      have hv := iv.1 input (List.getElem_mem hj)
      have got := found inputs vals
      rw [defInput] at got
      obtain ⟨a,b,valid,coh,reads,lower⟩ :=
        ScopedLambda.access_principal index [] hv got target typed
      let x := bothViews a b
      exact ⟨x,(fun _ => ⟨valid,lower.1,coh⟩),
        (fun _ absent => (List.not_mem_nil absent).elim),
        ⟨⟨input,atInput,valid,reads CastTable.empty⟩,trivial⟩,shares_nil _ _,lower⟩
  · constructor
    · intro inputs vals x d iv coh dv rows h sh
      apply LocalTyping.var (found inputs vals)
      apply BindingTyping.parameter dv
      intro c
      obtain ⟨q,hit,_,test⟩ := (h c).2
      have id : fallbackInput inputs j = q := by simp [fallbackInput,hit]
      rwa [id]
    · intro inputs vals d iv dv typed
      have hj : j < inputs.length := iv.2.2.1.symm ▸ inScope
      let input := inputs[j]'hj
      have atInput : inputs[j]? = some input := List.getElem?_eq_getElem hj
      have eq : fallbackInput inputs j = input := by simp [fallbackInput,atInput]
      have got := found inputs vals
      rw [eq] at got
      let x : Assignment 0 := fun _ i => Fin.elim0 i
      refine ⟨x,fun i => Fin.elim0 i,fun _ h => (List.not_mem_nil h).elim,trivial,shares_nil _ _,?_⟩
      exact ⟨input,atInput,dv,(parameter_path_check_principal typed) index [] input rfl got
        (iv.1 input (List.getElem_mem hj))⟩

private def ReadModel (E : List EnumDecl) (b : Binding) : {p : Polarity} → Ty Empty p → Prop
  | .producer,t => BindingTyping E b t ∨ ∃ u, BindingTyping E b u ∧ Subtype u t
  | .demand,t => BindingTyping E b t ∨ ∃ u, BindingTyping E b u ∧ Accepts CastTable.empty u t

private theorem readModel_any {E : List EnumDecl} {ctx : List Binding} {e : Expr}
    {p : Polarity} {t : Ty Empty p} (ht : LocalTyping E ctx e t) :
    ∀ j b, e = .var j → ctx[j]? = some b → ReadModel E b t := by
  induction ht using LocalTyping.rec (motive_2 := fun _ {_} _ _ => True)
    (motive_3 := fun _ _ _ _ => True) (motive_4 := fun _ _ _ _ _ => True)
  all_goals try (intros; exact True.intro)
  case var p ctx j b t hit read _ =>
    intro z w eq other
    cases Expr.var.inj eq
    cases Option.some.inj (hit.symm.trans other)
    cases p with
    | producer => exact .inl read
    | demand => exact .inl read
  case subsume _ _ _ _ _ sub ih =>
    intro j b eq hit
    exact (ih j b eq hit).elim (fun h => .inr ⟨_,h,sub⟩)
      (fun ⟨u,h,l⟩ => .inr ⟨u,h,subTrans l sub⟩)
  case check _ _ _ _ _ fit ih =>
    intro j b eq hit
    exact (ih j b eq hit).elim (fun h => .inr ⟨_,h,fit⟩)
      (fun ⟨u,h,l⟩ => .inr ⟨u,h,l.2.2 _ _ fit⟩)
  all_goals intro j b impossible; cases impossible

private theorem readModel_iff {E : List EnumDecl} {ctx : List Binding}
    {j : Nat} {b : Binding} (hit : ctx[j]? = some b) {p : Polarity} (t : Ty Empty p) :
    LocalTyping E ctx (.var j) t ↔ ReadModel E b t := by
  refine ⟨fun typed => readModel_any typed _ _ rfl hit,?_⟩
  cases p with
  | producer =>
    intro h
    exact h.elim (.var hit) (fun ⟨_,read,sub⟩ => .subsume (.var hit read) sub)
  | demand =>
    intro h
    exact h.elim (.var hit) (fun ⟨_,read,fit⟩ => .check (.var hit read) fit)

private theorem linkMono_model {E : List EnumDecl} {q t : MonoTy}
    (qv : q.Valid) (proof : ReadModel E (.mono q) t) : Subtype q t := by
  rcases proof with h | ⟨u,h,sub⟩
  · cases h
    exact subRefl q qv
  · cases h
    exact sub

private theorem linkMono_exact {E : List EnumDecl} {Γ : World}
    (index j : Nat)
    (found : ∀ i v, (Γ i v)[index]? = some (.mono (fallbackVal v j)))
    (inScope : j < Γ.stored) :
    EExact E Γ (.var index) (linkMono j) := by
  constructor
  · intro i v x _ _ _ _ _ sh
    obtain ⟨q,eq,bs⟩ := sh (j,0) (.head _)
    have id : fallbackVal v j = q := by simp [fallbackVal,eq]
    have there := found i v
    rw [id] at there
    exact .subsume (.var there .mono) bs
  · intro i v target iv typed
    have hj : j < v.length := iv.2.2.2.symm ▸ inScope
    let q := v[j]'hj
    have stored : v[j]? = some q := List.getElem?_eq_getElem hj
    have qv := iv.2.1 q (List.getElem_mem hj)
    have id : fallbackVal v j = q := by simp [fallbackVal,stored]
    have read := found i v
    rw [id] at read
    have below := linkMono_model qv ((readModel_iff read target).mp typed)
    let x := oneValue q
    refine ⟨x,oneValue_coh q qv,(fun _ h => (List.not_mem_nil h).elim),trivial,?_,below⟩
    intro a ha
    cases List.mem_singleton.mp ha
    exact ⟨q,stored,subRefl _ qv⟩

private theorem mono_at_recover {E : List EnumDecl} {ctx : List Binding}
    {i : Nat} {q : MonoTy} (only : ctx[i]? = some (.mono q)) :
    recoverProducer E ctx (.var i) := by
  intro d typed
  rcases (readModel_iff only d).mp typed with h | ⟨u,h,fit⟩
  · cases h
  · exact ⟨u,.var only h,fit⟩

private theorem poly_at_typing {E : List EnumDecl} {ctx cap : List Binding} {rhs : Expr}
    {i : Nat} (only : ctx[i]? = some (.poly rhs cap)) {p : Polarity} (t : Ty Empty p) :
    LocalTyping E ctx (.var i) t ↔ LocalTyping E cap rhs t := by
  constructor
  · intro proof
    have model := (readModel_iff only t).mp proof
    cases p with
    | producer =>
      rcases model with h | ⟨_,h,sub⟩ <;> cases h
      · assumption
      · exact .subsume ‹_› sub
    | demand =>
      rcases model with h | ⟨_,h,fit⟩ <;> cases h
      · assumption
      · exact .check ‹_› fit
  · intro proof
    exact .var only (.poly proof)


private abbrev PacketPair := LResult × LPlan

private def DualExact (E : List EnumDecl) (Γ : World) (e : Expr) (p : PacketPair) : Prop :=
  EExact E Γ e p.1 ∧ KExact E Γ e p.2

private def FrameFits (E : List EnumDecl) (Γ : World) (frames : List PacketPair) : Prop :=
  ∀ j q, frames[j]? = some q → DualExact E Γ (.var j) q

private def offsetNeeds {n : Nat} (k : Nat) (xs : Needs n) : Needs n :=
  xs.map fun a => (k+a.1,a.2)
private def offsetShares {n : Nat} (k : Nat) (xs : Shares n) : Shares n :=
  xs.map fun a => (k+a.1,a.2)

private theorem checkNeeds_offset {n : Nat} (k : Nat) (xs : Needs n)
    (x : Assignment n) (c : CastTable) (i : List Demand) :
    checkNeeds c i x (offsetNeeds k xs) ↔ checkNeeds c (i.drop k) x xs := by
  induction xs with
  | nil => rfl
  | cons a r ih =>
    obtain ⟨j,t⟩ := a
    change (_ ∧ checkNeeds c i x (offsetNeeds k r)) ↔
      (∃ d, (i.drop k)[j]? = some d ∧ (t.subst x).Valid ∧ Guarantees c d (t.subst x)) ∧
        checkNeeds c (i.drop k) x r
    rw [ih,List.getElem?_drop]

private theorem checkShares_offset {n : Nat} (k : Nat) (xs : Shares n)
    (x : Assignment n) (v : List MonoTy) :
    checkShares v x (offsetShares k xs) ↔ checkShares (v.drop k) x xs := by
  constructor
  · intro h a ha
    have found := h (k+a.1,a.2) (List.mem_map.mpr ⟨a,ha,rfl⟩)
    rw [List.getElem?_drop]
    exact found
  · intro h a ha
    obtain ⟨q,m,rfl⟩ := List.mem_map.mp ha
    have found := h q m
    rwa [List.getElem?_drop] at found

private def offsetSink {n : Nat} (k : Nat) : CheckSink n → CheckSink n
  | .direct j => .direct (k+j)
  | .produced t => .produced t

private def offsetE (l m : Nat) (e : LResult) : LResult :=
  ⟨{e.1 with demands := offsetNeeds l e.1.demands},offsetShares m e.2⟩

private def offsetK (l m : Nat) (e : LPlan) : LPlan :=
  ⟨{e.1 with needs := offsetNeeds l e.1.needs, sink := offsetSink l e.1.sink},offsetShares m e.2⟩

private def offsetPair (l m : Nat) (q : PacketPair) : PacketPair :=
  (offsetE l m q.1,offsetK l m q.2)

private theorem deliver_offset (l m : Nat) (r : LPlan) (x : Assignment r.1.size)
    (i : List Demand) (c : CastTable) (d : Demand) :
    (offsetK l m r).1.deliver x i c d ↔ r.1.deliver x (i.drop l) c d := by
  cases h : r.1.sink with
  | direct _ => simp only [offsetK,CheckPlan.deliver,h,offsetSink,List.getElem?_drop]
  | produced _ => simp only [offsetK,CheckPlan.deliver,h,offsetSink]

private theorem EExact.changeWorld {E : List EnumDecl} {Γ Θ : World}
    {e f : Expr} {p : LResult} (old : EExact E Γ e p) (l m : Nat)
    (ok : ∀ i v, ValidWorld Θ i v → ValidWorld Γ (i.drop l) (v.drop m))
    (typing : ∀ i v (t : MonoTy), LocalTyping E (Θ i v) f t ↔
      LocalTyping E (Γ (i.drop l) (v.drop m)) e t) :
    EExact E Θ f (offsetE l m p) := by
  constructor
  · intro i v x iv c rows valid needs sh
    apply (typing i v _).mpr
    exact old.1 _ _ x (ok i v iv) c rows valid
      (fun c => (checkNeeds_offset _ _ _ _ _).mp (needs c)) ((checkShares_offset _ _ _ _).mp sh)
  · intro i v t iv typed
    obtain ⟨x,c,r,n,sh,sub⟩ := old.2 _ _ t (ok i v iv) ((typing i v t).mp typed)
    exact ⟨x,c,r,(checkNeeds_offset _ _ _ _ _).mpr n,(checkShares_offset _ _ _ _).mpr sh,sub⟩

private theorem KExact.changeWorld {E : List EnumDecl} {Γ Θ : World}
    {e f : Expr} {p : LPlan} (old : KExact E Γ e p) (l m : Nat)
    (ok : ∀ i v, ValidWorld Θ i v → ValidWorld Γ (i.drop l) (v.drop m))
    (typing : ∀ i v (t : Demand), LocalTyping E (Θ i v) f t ↔
      LocalTyping E (Γ (i.drop l) (v.drop m)) e t) :
    KExact E Θ f (offsetK l m p) := by
  constructor
  · intro i v x d iv c dv rows h sh
    apply (typing i v _).mpr
    exact old.1 _ _ x d (ok i v iv) c dv rows
      (fun c => ⟨(checkNeeds_offset _ _ _ _ _).mp (h c).1,(deliver_offset _ _ _ _ _ _ _).mp (h c).2⟩)
      ((checkShares_offset _ _ _ _).mp sh)
  · intro i v d iv dv typed
    obtain ⟨x,c,r,n,sh,fit⟩ := old.2 _ _ d (ok i v iv) dv ((typing i v d).mp typed)
    exact ⟨x,c,r,(checkNeeds_offset _ _ _ _ _).mpr n,(checkShares_offset _ _ _ _).mpr sh,
      (deliver_offset _ _ _ _ _ _ _).mpr fit⟩

private theorem varContext_tail {E : List EnumDecl} {Γ : List Binding}
    (b : Binding) (j : Nat) {p : Polarity} (t : Ty Empty p) :
    LocalTyping E (b::Γ) (.var (j+1)) t ↔ LocalTyping E Γ (.var j) t := by
  cases h : Γ[j]? with
  | none =>
    have h' : (b::Γ)[j+1]? = none := h
    have notyp {ctx : List Binding} {j : Nat} (gone : ctx[j]? = none) :
        ¬ LocalTyping E ctx (.var j) t := by
      have inv {ctx : List Binding} {e : Expr} {p : Polarity} {t : Ty Empty p}
          (h : LocalTyping E ctx e t) :
          ∀ j, e = .var j → ∃ v, ctx[j]? = some v := by
        induction h using LocalTyping.rec (motive_2 := fun _ {_} _ _ => True)
          (motive_3 := fun _ _ _ _ => True) (motive_4 := fun _ _ _ _ _ => True)
        all_goals try (intros; exact True.intro)
        case var _ _ i b _ seen _ _ =>
          intro j eq
          cases Expr.var.inj eq
          exact ⟨b,seen⟩
        case subsume _ _ _ _ _ _ ih => exact ih
        case check _ _ _ _ _ _ ih => exact ih
        all_goals intro i impossible; cases impossible
      intro proof
      obtain ⟨v,hit⟩ := inv proof j rfl
      rw [gone] at hit
      contradiction
    exact ⟨fun h => (notyp h' h).elim,fun proof => (notyp h proof).elim⟩
  | some a =>
    have h' : (b::Γ)[j+1]? = some a := h
    exact (readModel_iff h' t).trans (readModel_iff h t).symm

private theorem liftFrames {E : List EnumDecl} {Γ Θ : World}
    {frames : List PacketPair} {head : PacketPair}
    (l m : Nat) (old : FrameFits E Γ frames)
    (newHead : DualExact E Θ (.var 0) head)
    (valid : ∀ i v, ValidWorld Θ i v → ValidWorld Γ (i.drop l) (v.drop m))
    (near : ∀ i v, ∃ b, Θ i v = b :: Γ (i.drop l) (v.drop m)) :
    FrameFits E Θ (head :: frames.map (offsetPair l m)) := by
  intro j q h
  cases j with
  | zero =>
    have h : some head = some q := h
    cases Option.some.inj h
    exact newHead
  | succ j =>
    change (frames.map (offsetPair l m))[j]? = some q at h
    rw [List.getElem?_map] at h
    obtain ⟨p,got,eq⟩ := Option.map_eq_some_iff.mp h
    subst q
    have prev := old j p got
    have moved (i : List Demand) (v : List MonoTy) {p : Polarity} (t : Ty Empty p) :
        LocalTyping E (Θ i v) (.var (j+1)) t ↔
          LocalTyping E (Γ (i.drop l) (v.drop m)) (.var j) t := by
      obtain ⟨b,eq⟩ := near i v
      rw [eq]
      exact varContext_tail b j t
    exact ⟨prev.1.changeWorld l m valid (fun i v t => moved i v t),prev.2.changeWorld l m valid (fun i v t => moved i v t)⟩

private abbrev paramFrame : PacketPair := (linkParam 0,linkDirect 0)
private abbrev monoFrame : PacketPair := (linkMono 0,linkProducer (linkMono 0))

private theorem drop_validLambda (Γ : World) (i : List Demand) (v : List MonoTy)
    (h : ValidWorld (underLambda Γ) i v) : ValidWorld Γ (i.drop 1) (v.drop 0) := by
  cases i with
  | nil => have impossible := h.2.2.1; simp [underLambda] at impossible
  | cons d i =>
    have len : i.length + 1 = Γ.lambdas + 1 := h.2.2.1
    exact ⟨(fun a mem => h.1 a (.tail _ mem)),h.2.1,Nat.succ.inj len,h.2.2.2⟩

private theorem drop_validMono (Γ : World) (i : List Demand) (v : List MonoTy)
    (h : ValidWorld (underMono Γ) i v) : ValidWorld Γ (i.drop 0) (v.drop 1) := by
  cases v with
  | nil => have impossible := h.2.2.2; simp [underMono] at impossible
  | cons q v =>
    have len : v.length + 1 = Γ.stored + 1 := h.2.2.2
    exact ⟨h.1,(fun t mem => h.2.1 t (.tail _ mem)),h.2.2.1,Nat.succ.inj len⟩

private theorem frameLambda {E : List EnumDecl} {Γ : World} {frames : List PacketPair}
    (h : FrameFits E Γ frames) :
    FrameFits E (underLambda Γ) (paramFrame :: frames.map (offsetPair 1 0)) := by
  apply liftFrames 1 0 h
  · exact linkParam_exact 0 0 (fun i v => by cases i <;> rfl) (Nat.zero_lt_succ _)
  · exact drop_validLambda Γ
  · intro i v
    cases i <;> exact ⟨_,rfl⟩

private theorem frameMono {E : List EnumDecl} {Γ : World} {frames : List PacketPair}
    (h : FrameFits E Γ frames) :
    FrameFits E (underMono Γ) (monoFrame :: frames.map (offsetPair 0 1)) := by
  apply liftFrames 0 1 h
  · have got (i : List Demand) (v : List MonoTy) :
        ((underMono Γ) i v)[0]? = some (.mono (fallbackVal v 0)) := by cases v <;> rfl
    have one := linkMono_exact (E := E) 0 0 got (Nat.zero_lt_succ _)
    exact ⟨one,linkProducer_exact one (fun i v => mono_at_recover (got i v))⟩
  · exact drop_validMono Γ
  · intro i v
    cases v <;> exact ⟨_,rfl⟩

private theorem frameReplay {E : List EnumDecl} {Γ : World} {frames : List PacketPair}
    {rhs : Expr} {pair : PacketPair}
    (h : FrameFits E Γ frames) (replay : DualExact E Γ rhs pair) :
    FrameFits E (underValue rhs Γ) (offsetPair 0 0 pair :: frames.map (offsetPair 0 0)) := by
  apply liftFrames 0 0 h
  · have shift (i : List Demand) (v : List MonoTy) (ok : ValidWorld (underValue rhs Γ) i v) :
        ValidWorld Γ (i.drop 0) (v.drop 0) := ok
    have localPoly (i : List Demand) (v : List MonoTy) {p : Polarity} (t : Ty Empty p) :
        LocalTyping E ((underValue rhs Γ) i v) (.var 0) t ↔
          LocalTyping E (Γ (i.drop 0) (v.drop 0)) rhs t := poly_at_typing rfl t
    exact ⟨replay.1.changeWorld 0 0 shift (fun i v t => localPoly i v t),replay.2.changeWorld 0 0 shift (fun i v t => localPoly i v t)⟩
  · exact fun i v h => h
  · exact fun i v => ⟨_,rfl⟩


/-- The body telescope is immutable. Going out of a shared let, its
zero-labelled use sites become subtype edges from one producer slot. -/
private def freshLinks {n m : Nat} (keep : Bool) (f : Fin n → Fin m)
    (xs : Shares n) : Shares m :=
  if keep then renameShares f xs else
    xs.filterMap fun (j,k) => if j = 0 then none else some (j-1,f k)

private def connectShares {n m : Nat} (keep : Bool) (f : Fin n → Fin m) (site : Fin m)
    (xs : Shares n) : List (Bound (Fin m)) :=
  if keep then [] else
    xs.filterMap fun (j,k) => if j = 0 then some (.subtype (.param site) (.param (f k))) else none

private theorem share_connect {n m : Nat} (keep : Bool) (f : Fin n → Fin m)
    (site : Fin m) (vals : List MonoTy) (x : Assignment m) (xs : Shares n) :
    Rows x (connectShares keep f site xs) ∧ checkShares vals x (freshLinks keep f xs) ↔
      checkShares (if keep then vals else x .producer site :: vals) (via f x) xs := by
  cases keep with
  | true =>
    change Rows x [] ∧ checkShares vals x (renameShares f xs) ↔ checkShares vals (via f x) xs
    exact ⟨fun ⟨_,h⟩ => (checkShares_via _ _ _ _).mp h,
      fun h => ⟨(fun _ h => (List.not_mem_nil h).elim),(checkShares_via _ _ _ _).mpr h⟩⟩
  | false =>
    simp only [connectShares,freshLinks,Bool.false_eq_true,ite_false]
    induction xs with
    | nil => exact ⟨fun _ => shares_nil _ _,fun _ => ⟨(fun _ h => (List.not_mem_nil h).elim),shares_nil _ _⟩⟩
    | cons a rest ih =>
      obtain ⟨j,k⟩ := a
      have peel {z : List MonoTy} {n : Nat} {x : Assignment n} (a : Nat × Fin n) (r : Shares n) :
          checkShares z x (a::r) ↔
            (∃ t, z[a.1]? = some t ∧ Subtype t (x .producer a.2)) ∧ checkShares z x r := by
        constructor
        · intro h
          exact ⟨h _ (.head _),fun s m => h s (.tail _ m)⟩
        · intro ⟨h,k⟩ s m
          rcases List.mem_cons.mp m with rfl | m
          · exact h
          · exact k s m
      cases j with
      | zero =>
        simp only [ite_true,List.filterMap,rows_cons,Centers.Holds,Ty.subst]
        rw [peel]
        constructor
        · intro ⟨⟨sub,rows⟩,sh⟩
          exact ⟨⟨_,rfl,sub⟩,ih.mp ⟨rows,sh⟩⟩
        · rintro ⟨⟨q,id,sub⟩,sh⟩
          change some (x .producer site) = some q at id
          cases Option.some.inj id
          obtain ⟨r,s⟩ := ih.mpr sh
          exact ⟨⟨sub,r⟩,s⟩
      | succ j =>
        simp only [List.filterMap_cons,Nat.succ_ne_zero,ite_false,Nat.add_sub_cancel]
        rw [peel,peel]
        constructor
        · intro ⟨rows,sh,s⟩
          exact ⟨sh,ih.mp ⟨rows,s⟩⟩
        · intro ⟨sh,s⟩
          obtain ⟨b,c⟩ := ih.mpr s
          exact ⟨b,sh,c⟩

private structure OpenRows where
  size : Nat
  rows : List (Bound (Fin size))
  needs : Needs size
  links : Shares size

private abbrev resultRows (r : LResult) : OpenRows :=
  ⟨r.1.packet.parameters,r.1.packet.bounds,r.1.demands,r.2⟩
private abbrev planRows (p : LPlan) : OpenRows := ⟨p.1.size,p.1.rows,p.1.needs,p.2⟩

private abbrev shareCount (r : LResult) (b : OpenRows) :=
  r.1.packet.parameters + b.size + 1
private abbrev shareLeft (r : LResult) (b : OpenRows) :
    Fin r.1.packet.parameters → Fin (shareCount r b) :=
  Application.left 1 ∘ Application.left b.size
private abbrev shareRight (r : LResult) (b : OpenRows) : Fin b.size → Fin (shareCount r b) :=
  Application.left 1 ∘ Application.right r.1.packet.parameters
private abbrev shareCenter (r : LResult) (b : OpenRows) : Fin (shareCount r b) :=
  Application.right (r.1.packet.parameters+b.size) (0 : Fin 1)

private def shareRows (keep : Bool) (r : LResult) (b : OpenRows) : OpenRows :=
  ⟨shareCount r b,
    .subtype (Application.rename (shareLeft r b) r.1.packet.body) (.param (shareCenter r b)) ::
      (r.1.packet.bounds.map (Application.mapBound (shareLeft r b)) ++
      b.rows.map (Application.mapBound (shareRight r b)) ++
      connectShares keep (shareRight r b) (shareCenter r b) b.links),
    renameNeeds (shareLeft r b) r.1.demands ++ renameNeeds (shareRight r b) b.needs,
    renameShares (shareLeft r b) r.2 ++ freshLinks keep (shareRight r b) b.links⟩

private theorem shareSplit (keep : Bool) (r : LResult) (b : OpenRows)
    (x : Assignment (shareCount r b)) (i : List Demand) (v : List MonoTy) (c : CastTable) :
    Rows x (shareRows keep r b).rows ∧ checkNeeds c i x (shareRows keep r b).needs ∧
      checkShares v x (shareRows keep r b).links ↔
    let l := via (shareLeft r b) x
    let p := via (shareRight r b) x
    let q := x .producer (shareCenter r b)
    (Subtype (r.1.packet.body.subst l) q ∧ Rows l r.1.packet.bounds ∧
      checkNeeds c i l r.1.demands ∧ checkShares v l r.2) ∧
    (Rows p b.rows ∧ checkNeeds c i p b.needs ∧
      checkShares (if keep then v else q::v) p b.links) := by
  simp only [shareRows, rows_cons, rows_append, via_rows, Centers.Holds, Application.subst_rename,
    Ty.subst,checkNeeds_append,checkNeeds_via,checkShares_append,checkShares_via]
  constructor
  · rintro ⟨⟨h,⟨lr,rr⟩,alias⟩,⟨ln,rn⟩,ls,rs⟩
    exact ⟨⟨h,lr,ln,ls⟩,rr,rn,(share_connect keep _ _ _ _ _).mp ⟨alias,rs⟩⟩
  · rintro ⟨⟨h,lr,ln,ls⟩,rr,rn,sh⟩
    obtain ⟨links,other⟩ := (share_connect keep _ _ _ _ _).mpr sh
    exact ⟨⟨h,⟨lr,rr⟩,links⟩,⟨ln,rn⟩,ls,other⟩

private def shareJoin {r : LResult} {s : OpenRows}
    (a : Assignment r.1.packet.parameters) (b : Assignment s.size) (q : MonoTy) :
    Assignment (shareCount r s) := LambdaReads.joined (LambdaReads.joined a b) (oneValue q)

private theorem shareJoin_left {r : LResult} {s : OpenRows}
    (a : Assignment r.1.packet.parameters) (b : Assignment s.size) (q : MonoTy) :
    via (shareLeft r s) (shareJoin (r := r) (s := s) a b q) = a := by
  funext p j
  change LambdaReads.joined (LambdaReads.joined a b) (oneValue q) p
    (Application.left 1 (Application.left s.size j)) = a p j
  rw [LambdaReads.joined_left,LambdaReads.joined_left]

private theorem shareJoin_right {r : LResult} {s : OpenRows}
    (a : Assignment r.1.packet.parameters) (b : Assignment s.size) (q : MonoTy) :
    via (shareRight r s) (shareJoin (r := r) (s := s) a b q) = b := by
  funext p j
  change LambdaReads.joined (LambdaReads.joined a b) (oneValue q) p
    (Application.left 1 (Application.right r.1.packet.parameters j)) = b p j
  rw [LambdaReads.joined_left,LambdaReads.joined_right]

private theorem shareJoin_center {r : LResult} {s : OpenRows}
    (a : Assignment r.1.packet.parameters) (b : Assignment s.size) (q : MonoTy) :
    shareJoin (r := r) (s := s) a b q .producer (shareCenter r s) = q :=
  LambdaReads.joined_right (LambdaReads.joined a b) (oneValue q) .producer 0

private theorem shareJoin_coh {r : LResult} {s : OpenRows}
    (a : Assignment r.1.packet.parameters) (b : Assignment s.size) (q : MonoTy)
    (A : Coherent a) (B : Coherent b) (Q : q.Valid) :
    Coherent (shareJoin (r := r) (s := s) a b q) :=
  LambdaReads.joined_coherent _ _ (LambdaReads.joined_coherent _ _ A B) (oneValue_coh q Q)

private def nextWorld (keep : Bool) (rhs : Expr) (Γ : World) : World :=
  if keep then underValue rhs Γ else underMono Γ

private theorem nextWorld_get (keep : Bool) (rhs : Expr) (Γ : World)
    (i : List Demand) (v : List MonoTy) (q : MonoTy) :
    nextWorld keep rhs Γ i (if keep then v else q::v) =
      (if keep then .poly rhs (Γ i v) else .mono q) :: Γ i v := by
  cases keep <;> rfl

private theorem validNext (keep : Bool) (rhs : Expr) (Γ : World)
    (i : List Demand) (v : List MonoTy) (q : MonoTy)
    (iv : ValidWorld Γ i v) (qv : q.Valid) :
    ValidWorld (nextWorld keep rhs Γ) i (if keep then v else q::v) := by
  cases keep
  · exact validMono Γ i v q iv qv
  · exact iv

private theorem let_normal (rhs body : Expr) {E : List EnumDecl} {ctx : List Binding}
    {p : Polarity} (t : Ty Empty p) :
    LocalTyping E ctx (.letE rhs body) t ↔
      ∃ q : MonoTy, LocalTyping E ctx rhs q ∧
        LocalTyping E ((if rhs.isValue then .poly rhs ctx else .mono q)::ctx) body t := by
  cases h : rhs.isValue with
  | false =>
    simp only [Bool.false_eq_true,ite_false]
    constructor
    · intro proof
      obtain ⟨q,typed,rel⟩ := (let_typing_iff rhs body t).mp proof
      refine ⟨q,typed,rel.elim id ?_⟩
      intro ⟨absurd,_⟩
      cases h.symm.trans absurd
    · rintro ⟨q,a,b⟩
      exact .letMono a b
  | true =>
    simp only [ite_true]
    rw [value_let_iff h]
    constructor
    · rintro ⟨⟨q,a⟩,b⟩
      exact ⟨q,a,b⟩
    · rintro ⟨q,a,b⟩
      exact ⟨⟨q,a⟩,b⟩

private def linkLetE (keep : Bool) (r b : LResult) : LResult :=
  let out := shareRows keep r (resultRows b)
  ⟨⟨⟨out.size,out.rows,Application.rename (shareRight r (resultRows b)) b.1.packet.body⟩,out.needs⟩,out.links⟩

private theorem linkLetE_exact {E : List EnumDecl} {Γ : World} {rhs body : Expr}
    {r b : LResult} (a : EExact E Γ rhs r)
    (s : EExact E (nextWorld rhs.isValue rhs Γ) body b) :
    EExact E Γ (.letE rhs body) (linkLetE rhs.isValue r b) := by
  let z := resultRows b
  let k := rhs.isValue
  constructor
  · intro i v x iv coh rows valid needs links
    change Assignment (shareCount r z) at x
    let q := x .producer (shareCenter r z)
    let w := if k then v else q::v
    have splits (c : CastTable) := (shareSplit k r z x i v c).mp ⟨rows,needs c,links⟩
    have left := (splits CastTable.empty).1
    have right := (splits CastTable.empty).2
    have original := a.1 i v _ iv (via_coherent _ _ coh) left.2.1 left.1.1
      (fun c => (splits c).1.2.2.1) left.2.2.2
    change ((Application.rename (shareRight r z) b.1.packet.body).subst x).Valid at valid
    rw [Application.subst_rename] at valid
    have final := s.1 i w _ (validNext k rhs Γ i v q iv left.1.2.1) (via_coherent _ _ coh) right.1 valid
      (fun c => (splits c).2.2.1) right.2.2
    have ctx := nextWorld_get k rhs Γ i v q
    change LocalTyping E (nextWorld k rhs Γ i w) body _ at final
    rw [ctx] at final
    apply (let_normal rhs body _).mpr
    change ∃ t : MonoTy, LocalTyping E (Γ i v) rhs t ∧
      LocalTyping E ((if k then .poly rhs (Γ i v) else .mono t)::Γ i v) body _
    refine ⟨q,.subsume original left.1,?_⟩
    change LocalTyping E _ body ((Application.rename (shareRight r z) b.1.packet.body).subst x)
    rwa [Application.subst_rename]
  · intro i v t iv typed
    obtain ⟨q,original,final⟩ := (let_normal rhs body t).mp typed
    have finished : LocalTyping E (nextWorld k rhs Γ i (if k then v else q::v)) body t :=
      (nextWorld_get k rhs Γ i v q).symm ▸ final
    obtain ⟨l,lc,lr,ln,ls,sub⟩ := a.2 i v q iv original
    obtain ⟨p,pc,pr,pn,ps,low⟩ := s.2 i _ t (validNext k rhs Γ i v q iv sub.2.1) finished
    let x : Assignment (shareCount r z) := shareJoin (r := r) (s := z) l p q
    have xl : via (shareLeft r z) x = l := shareJoin_left (r := r) (s := z) l p q
    have xp : via (shareRight r z) x = p := shareJoin_right (r := r) (s := z) l p q
    have xq : x .producer (shareCenter r z) = q := shareJoin_center (r := r) (s := z) l p q
    have H := (shareSplit k r z x i v CastTable.empty).mpr (by
      dsimp only at *
      rw [xl,xp,xq]
      exact ⟨⟨sub,lr,ln,ls⟩,pr,pn,ps⟩)
    refine ⟨x,shareJoin_coh (r := r) (s := z) _ _ _ lc pc sub.2.1,H.1,H.2.1,H.2.2,?_⟩
    change Subtype ((Application.rename (shareRight r z) b.1.packet.body).subst x) t
    rw [Application.subst_rename]
    change Subtype (b.1.packet.body.subst (via (shareRight r z) x)) t
    rwa [xp]

private def raiseSink {n m : Nat} (f : Fin n → Fin m) : CheckSink n → CheckSink m
  | .direct j => .direct j
  | .produced t => .produced (Application.rename f t)

private def linkLetK (keep : Bool) (r : LResult) (b : LPlan) : LPlan :=
  let out := shareRows keep r (planRows b)
  ⟨⟨out.size,out.rows,out.needs,b.1.path,raiseSink (shareRight r (planRows b)) b.1.sink⟩,out.links⟩

private theorem linkLetK_deliver (keep : Bool) (r : LResult) (b : LPlan)
    (x : Assignment (shareCount r (planRows b))) (i : List Demand) (c : CastTable) (d : Demand) :
    (linkLetK keep r b).1.deliver x i c d ↔
      b.1.deliver (via (shareRight r (planRows b)) x) i c d := by
  cases h : b.1.sink with
  | direct j => simp only [linkLetK,CheckPlan.deliver,h,raiseSink]
  | produced t =>
    simp only [linkLetK,CheckPlan.deliver,h,raiseSink]
    change Accepts _ ((Application.rename (shareRight r (planRows b)) t).subst x) _ ↔ _
    rw [Application.subst_rename]
    rfl

private theorem linkLetK_exact {E : List EnumDecl} {Γ : World} {rhs body : Expr}
    {r : LResult} {b : LPlan} (a : EExact E Γ rhs r)
    (s : KExact E (nextWorld rhs.isValue rhs Γ) body b) :
    KExact E Γ (.letE rhs body) (linkLetK rhs.isValue r b) := by
  let z := planRows b
  let k := rhs.isValue
  constructor
  · intro i v x d iv coh dv rows needs links
    change Assignment (shareCount r z) at x
    let q := x .producer (shareCenter r z)
    let w := if k then v else q::v
    have splits (c : CastTable) := (shareSplit k r z x i v c).mp ⟨rows,(needs c).1,links⟩
    have left := (splits CastTable.empty).1
    have right := (splits CastTable.empty).2
    have original := a.1 i v _ iv (via_coherent _ _ coh) left.2.1 left.1.1
      (fun c => (splits c).1.2.2.1) left.2.2.2
    have final := s.1 i w _ d (validNext k rhs Γ i v q iv left.1.2.1) (via_coherent _ _ coh)
      dv right.1 (fun c => ⟨(splits c).2.2.1,(linkLetK_deliver k r b x i c d).mp (needs c).2⟩) right.2.2
    have ctx := nextWorld_get k rhs Γ i v q
    change LocalTyping E (nextWorld k rhs Γ i w) body _ at final
    rw [ctx] at final
    exact (let_normal rhs body d).mpr ⟨q,.subsume original left.1,final⟩
  · intro i v d iv dv typed
    obtain ⟨q,original,final⟩ := (let_normal rhs body d).mp typed
    have finished : LocalTyping E (nextWorld k rhs Γ i (if k then v else q::v)) body d :=
      (nextWorld_get k rhs Γ i v q).symm ▸ final
    obtain ⟨l,lc,lr,ln,ls,sub⟩ := a.2 i v q iv original
    obtain ⟨p,pc,pr,pn,ps,got⟩ := s.2 i _ d (validNext k rhs Γ i v q iv sub.2.1) dv finished
    let x : Assignment (shareCount r z) := shareJoin (r := r) (s := z) l p q
    have xl : via (shareLeft r z) x = l := shareJoin_left (r := r) (s := z) l p q
    have xp : via (shareRight r z) x = p := shareJoin_right (r := r) (s := z) l p q
    have xq : x .producer (shareCenter r z) = q := shareJoin_center (r := r) (s := z) l p q
    have H := (shareSplit k r z x i v CastTable.empty).mpr (by
      dsimp only at *
      rw [xl,xp,xq]
      exact ⟨⟨sub,lr,ln,ls⟩,pr,pn,ps⟩)
    refine ⟨x,shareJoin_coh (r := r) (s := z) _ _ _ lc pc sub.2.1,H.1,H.2.1,H.2.2,?_⟩
    apply (linkLetK_deliver k r b x i _ _).mpr
    change b.1.deliver (via (shareRight r z) x) i CastTable.empty d
    rwa [xp]


private abbrev resultPair (r : LResult) : PacketPair := (r,linkProducer r)
private abbrev rootWorld (env : Env) : World := ⟨fun _ _ => env.locals.map Binding.signature,0,0⟩
private def rootFrames (env : Env) : List PacketPair :=
  env.locals.map fun s => resultPair (linkSig s)

private def nextFrames (keep : Bool) (r : PacketPair) (frames : List PacketPair) : List PacketPair :=
  if keep then offsetPair 0 0 r :: frames.map (offsetPair 0 0)
  else monoFrame :: frames.map (offsetPair 0 1)

private theorem nextFrames_fits {E : List EnumDecl} {Γ : World} {frames : List PacketPair}
    {rhs : Expr} {r : PacketPair} (h : FrameFits E Γ frames) (q : DualExact E Γ rhs r) :
    FrameFits E (nextWorld rhs.isValue rhs Γ) (nextFrames rhs.isValue r frames) := by
  cases t : rhs.isValue with
  | false => simpa only [nextWorld,nextFrames,t,Bool.false_eq_true,ite_false] using frameMono h
  | true => simpa only [nextWorld,nextFrames,t,ite_true] using frameReplay h q

private theorem rootFrames_fits (env : Env) :
    FrameFits env.enums (rootWorld env) (rootFrames env) := by
  intro j q eq
  change (env.locals.map (fun s => resultPair (linkSig s)))[j]? = some q at eq
  rw [List.getElem?_map] at eq
  obtain ⟨s,hit,rfl⟩ := Option.map_eq_some_iff.mp eq
  have find (i : List Demand) (v : List MonoTy) :
      ((rootWorld env) i v)[j]? = some (.signature s) := by
    change (env.locals.map Binding.signature)[j]? = _
    rw [List.getElem?_map,hit]
    rfl
  have E := linkSig_exact (E := env.enums) j s find
  exact ⟨E,linkProducer_exact E (fun i v => signature_at_recover (find i v))⟩

/-- Pushing an entire payload list uses the same stored producer discipline as
a computation let. Written payload order equals de Bruijn order. -/
private def payloadWorld : Nat → World → World
  | 0, Γ => Γ
  | n+1, Γ => underMono (payloadWorld n Γ)

private def payloadFrames : Nat → List PacketPair → List PacketPair
  | 0, frames => frames
  | n+1, frames => monoFrame :: (payloadFrames n frames).map (offsetPair 0 1)

private theorem payloadWorld_apply (Γ : World) (inputs : List Demand)
    (outer types : List MonoTy) :
    payloadWorld types.length Γ inputs (types ++ outer) =
      types.map Binding.mono ++ Γ inputs outer := by
  induction types with
  | nil => rfl
  | cons q next ih =>
    change .mono q :: payloadWorld next.length Γ inputs (next++outer) =
      .mono q :: (next.map Binding.mono ++ Γ inputs outer)
    rw [ih]

private theorem payloadWorld_valid (Γ : World) (inputs : List Demand)
    (outer types : List MonoTy) (iv : ValidWorld Γ inputs outer)
    (typed : ∀ t ∈ types, t.Valid) :
    ValidWorld (payloadWorld types.length Γ) inputs (types ++ outer) := by
  induction types with
  | nil => exact iv
  | cons q next ih =>
    exact validMono _ inputs _ q (ih (fun t mem => typed t (.tail _ mem))) (typed q (.head _))

private theorem payloadFrames_fits {E : List EnumDecl} {Γ : World} {fs : List PacketPair}
    (h : FrameFits E Γ fs) (k : Nat) : FrameFits E (payloadWorld k Γ) (payloadFrames k fs) := by
  induction k with
  | zero => exact h
  | succ n ih => exact frameMono ih

private def writtenDefault : Pattern → Bool
  | .wildcard | .bind => true
  | .ctor .. => false

private def writtenTag (family tag : Nat) : Pattern → Bool
  | .ctor actualFamily actualTag _ => family == actualFamily && tag == actualTag
  | .wildcard | .bind => false

/-- This is exactly the frozen coverage condition, exposed as data for
compiling case. It contains no assumption about a candidate solver. -/
private def CaseCovered (enums : List EnumDecl) (type : MonoTy) (arms : List (Pattern × Expr)) :
    Prop :=
  (∃ arm ∈ arms, writtenDefault arm.1 = true) ∨
    ∃ family decl args, type = .tycon family args ∧ enums[family]? = some decl ∧
      args.modes = decl.modes ∧
      ∀ tag, tag < decl.constructors.length →
        ∃ arm ∈ arms, writtenTag family tag arm.1 = true

private def CaseNormal (E : List EnumDecl) (ctx : List Binding) (e : Expr)
    {p : Polarity} (t : Ty Empty p) : Prop :=
  match p with
  | .producer => ∀ src as, e = .caseE src as →
    ∃ input, LocalTyping E ctx src input ∧ as ≠ [] ∧ CaseCovered E input as ∧
      ArmsTyping E ctx input as t
  | .demand => True

private theorem invertCaseNormal {E : List EnumDecl} {ctx : List Binding} {e : Expr}
    {p : Polarity} {t : Ty Empty p} (typed : LocalTyping E ctx e t) :
    CaseNormal E ctx e t := by
  induction typed using LocalTyping.rec (motive_2 := fun _ {_} _ _ => True)
    (motive_3 := fun _ _ _ _ => True) (motive_4 := fun _ _ _ _ _ => True)
  all_goals try (intros; exact True.intro)
  case caseE c source input arms out sourceTyped ne cover branches _ _ =>
    intro src as eq
    cases eq
    exact ⟨input,sourceTyped,ne,cover,branches⟩
  case subsume _ _ _ _ _ sub ih =>
    intro src as eq
    obtain ⟨input,typed,ne,cover,branches⟩ := ih src as eq
    exact ⟨input,typed,ne,cover,DeferredCase.widenArms branches _ sub⟩
  all_goals
    unfold CaseNormal
    split
    · intro _ _ impossible
      cases impossible
    · trivial

theorem case_typing_iff {E : List EnumDecl} {Γ : List Binding}
    (src : Expr) (arms : List (Pattern × Expr)) (t : MonoTy) :
    LocalTyping E Γ (.caseE src arms) t ↔
      ∃ input, LocalTyping E Γ src input ∧ arms ≠ [] ∧ CaseCovered E input arms ∧
        ArmsTyping E Γ input arms t :=
  ⟨fun h => invertCaseNormal h src arms rfl,
    fun ⟨_,source,ne,cover,branches⟩ => .caseE source ne cover branches⟩

private theorem case_recover (E : List EnumDecl) (Γ : List Binding)
    (src : Expr) (arms : List (Pattern × Expr)) : recoverProducer E Γ (.caseE src arms) := by
  intro d h
  cases h with
  | check typed check => exact ⟨_,typed,check⟩

/-- A pattern can contribute finitely many distinct payload producers. The
branch's read at a payload position becomes a row from that *same* producer.
Reads outside the pattern remain in the outer scope. -/
private def armAliasRows {n : Nat} (slots : List (Ty (Fin n) .producer))
    (refs : Shares n) : List (Bound (Fin n)) :=
  refs.filterMap fun (j,i) => slots[j]?.map fun t => .subtype t (.param i)

private def armOuterAliases {n : Nat} (slots : List (Ty (Fin n) .producer))
    (refs : Shares n) : Shares n :=
  refs.filterMap fun (j,i) => if j < slots.length then none else some (j-slots.length,i)

private theorem armAliasRows_exact {n : Nat}
    (slots : List (Ty (Fin n) .producer)) (refs : Shares n)
    (x : Assignment n) (outer : List MonoTy) :
    Rows x (armAliasRows slots refs) ∧ checkShares outer x (armOuterAliases slots refs) ↔
      checkShares (slots.map (Ty.subst x) ++ outer) x refs := by
  have inside (j : Nat) (t : Ty (Fin n) .producer) (hit : slots[j]? = some t) :
      (slots.map (Ty.subst x) ++ outer)[j]? = some (t.subst x) := by
    have h := (List.getElem?_eq_some_iff.mp hit).1
    have small : j < (slots.map (Ty.subst x)).length := by simpa only [List.length_map] using h
    rw [List.getElem?_append_left small,List.getElem?_map,hit]
    rfl
  have beside (j : Nat) (h : ¬ j < slots.length) :
      (slots.map (Ty.subst x) ++ outer)[j]? = outer[j-slots.length]? := by
    rw [List.getElem?_append_right (by rw [List.length_map]; omega),List.length_map]
  constructor
  · intro ⟨rows,sh⟩ a mem
    obtain ⟨j,i⟩ := a
    by_cases h : j < slots.length
    · let t := slots[j]'h
      have hit : slots[j]? = some t := List.getElem?_eq_getElem h
      have wanted : Bound.subtype t (.param i) ∈ armAliasRows slots refs := by
        apply List.mem_filterMap.mpr
        exact ⟨(j,i),mem,by simp [hit]⟩
      exact ⟨t.subst x,inside j t hit,rows _ wanted⟩
    · have wanted : (j-slots.length,i) ∈ armOuterAliases slots refs := by
        apply List.mem_filterMap.mpr
        exact ⟨(j,i),mem,by simp [h]⟩
      obtain ⟨t,hit,sub⟩ := sh _ wanted
      exact ⟨t,(beside j h).trans hit,sub⟩
  · intro total
    constructor
    · intro b hb
      obtain ⟨⟨j,i⟩,h,eq⟩ := List.mem_filterMap.mp hb
      change slots[j]?.map (fun t => Bound.subtype t (.param i)) = some b at eq
      obtain ⟨t,hit,rfl⟩ := Option.map_eq_some_iff.mp eq
      obtain ⟨p,seen,sub⟩ := total (j,i) h
      have same := Option.some.inj ((inside j t hit).symm.trans seen)
      cases same
      exact sub
    · intro z hz
      obtain ⟨⟨j,i⟩,mem,eq⟩ := List.mem_filterMap.mp hz
      by_cases h : j < slots.length
      · simp [h] at eq
      · simp only [h,ite_false] at eq
        cases Option.some.inj eq
        obtain ⟨p,hit,sub⟩ := total (j,i) mem
        exact ⟨p,(beside j h).symm.trans hit,sub⟩

#print axioms armAliasRows_exact



private abbrev plainArmWidth : Pattern → Option Nat
  | .wildcard => some 0
  | .bind => some 1
  | .ctor .. => none

private abbrev armJoinL (a b : LResult) :
    Fin a.1.packet.parameters → Fin (a.1.packet.parameters+b.1.packet.parameters) :=
  Application.left b.1.packet.parameters
private abbrev armJoinR (a b : LResult) :
    Fin b.1.packet.parameters → Fin (a.1.packet.parameters+b.1.packet.parameters) :=
  Application.right a.1.packet.parameters

private def armJoin (a b : LResult) : LResult :=
  ⟨⟨DeferredCase.packet a.1.packet b.1.packet,
      renameNeeds (armJoinL a b) a.1.demands ++ renameNeeds (armJoinR a b) b.1.demands⟩,
    renameShares (armJoinL a b) a.2 ++ renameShares (armJoinR a b) b.2⟩

private theorem armRows_split (a b : LResult)
    (x : Assignment (a.1.packet.parameters+b.1.packet.parameters)) :
    Rows x (armJoin a b).1.packet.bounds ↔
      Rows (via (armJoinL a b) x) a.1.packet.bounds ∧ Rows (via (armJoinR a b) x) b.1.packet.bounds := by
  simp only [armJoin,DeferredCase.packet,rows_append,via_rows]

private theorem armNeeds_split (a b : LResult) (x : Assignment (a.1.packet.parameters+b.1.packet.parameters))
    (c : CastTable) (i : List Demand) :
    checkNeeds c i x (armJoin a b).1.demands ↔
      checkNeeds c i (via (armJoinL a b) x) a.1.demands ∧ checkNeeds c i (via (armJoinR a b) x) b.1.demands := by
  simp only [armJoin,checkNeeds_append,checkNeeds_via]

private theorem armShares_split (a b : LResult) (x : Assignment (a.1.packet.parameters+b.1.packet.parameters))
    (v : List MonoTy) :
    checkShares v x (armJoin a b).2 ↔
      checkShares v (via (armJoinL a b) x) a.2 ∧ checkShares v (via (armJoinR a b) x) b.2 := by
  simp only [armJoin,checkShares_append,checkShares_via]

private theorem armValue_split (a b : LResult)
    (x : Assignment (a.1.packet.parameters+b.1.packet.parameters)) :
    (armJoin a b).1.packet.body.subst x =
      .union (a.1.packet.body.subst (via (armJoinL a b) x))
        (b.1.packet.body.subst (via (armJoinR a b) x)) := by
  change Ty.union ((Application.rename (armJoinL a b) a.1.packet.body).subst x)
    ((Application.rename (armJoinR a b) b.1.packet.body).subst x) = _
  rw [Application.subst_rename,Application.subst_rename]
  rfl

private def ArmDefault (arms : List (Pattern × Expr)) : Prop :=
  ∃ arm ∈ arms, writtenDefault arm.1 = true

/-- A centered invariant exposure is not mere interval overlap: typing
validity forces all four views to agree observationally. Consequently
opening the same input in two arms cannot create different invariant
observations even if one uses the raw-exposure clause. -/
theorem same_exposed_invariant_slot (lo p r : MonoTy) (hi d q : Demand)
    (v : ∀ table, Guarantees table lo hi)
    (pd : ∀ table, Guarantees table d p)
    (rq : ∀ table, Guarantees table q r)
    (left : (lo = p ∧ hi = d) ∨
      ∃ a b, lo = .union a p ∧ hi = .inter b d)
    (right : (lo = r ∧ hi = q) ∨
      ∃ a b, lo = .union a r ∧ hi = .inter b q) :
    (∀ tab n probe, Probe.holdsAt tab n p probe ↔ Probe.holdsAt tab n r probe) ∧
    (∀ tab n probe, Probe.holdsAt tab n d probe ↔ Probe.holdsAt tab n q probe) := by
  have A := DeferredCase.exposed_center_observations lo p hi d v pd left
  have B := DeferredCase.exposed_center_observations lo r hi q v rq right
  exact ⟨fun c n probe => ((A c n probe).1).symm.trans (B c n probe).1,
    fun c n probe => ((A c n probe).2.1).symm.trans (B c n probe).2.1⟩

#print axioms case_typing_iff
#print axioms same_exposed_invariant_slot

private inductive ExposureCoherent : TyArgs Empty .producer → Prop where
  | nil : ExposureCoherent .nil
  | cov {p as} : ExposureCoherent as → ExposureCoherent (.cov p as)
  | contra {d as} : ExposureCoherent as → ExposureCoherent (.contra d as)
  | unused {as} : ExposureCoherent as → ExposureCoherent (.unused as)
  | inv {p d as} : (∀ c, Guarantees c d p) → ExposureCoherent as → ExposureCoherent (.inv p d as)

/-- Covariance compares only the producing view, contravariance only the
demand view; a phantom carries no view. Invariance compares the observable
meaning of both views, not their spelling. -/
private inductive OpeningAgreement : TyArgs Empty .producer → TyArgs Empty .producer → Prop where
  | nil : OpeningAgreement .nil .nil
  | cov {p q a b} : p = q → OpeningAgreement a b → OpeningAgreement (.cov p a) (.cov q b)
  | contra {d e a b} : d = e → OpeningAgreement a b → OpeningAgreement (.contra d a) (.contra e b)
  | unused {a b} : OpeningAgreement a b → OpeningAgreement (.unused a) (.unused b)
  | inv {p d q e a b} :
      (∀ c n test, Probe.holdsAt c n p test ↔ Probe.holdsAt c n q test) →
      (∀ c n test, Probe.holdsAt c n d test ↔ Probe.holdsAt c n e test) →
      OpeningAgreement a b → OpeningAgreement (.inv p d a) (.inv q e b)

theorem openings_agree {source a b : TyArgs Empty .producer}
    (valid : source.Valid) (u : ExposureCoherent a) (v : ExposureCoherent b)
    (A : source.Exposes a) (B : source.Exposes b) :
    OpeningAgreement a b := by
  induction u generalizing source b with
  | nil =>
    cases source <;> cases v <;> simp only [TyArgs.Exposes] at A B <;> try contradiction
    exact .nil
  | cov tail ih =>
    cases source <;> cases v <;> simp only [TyArgs.Exposes] at A B <;> try contradiction
    exact .cov (A.1.symm.trans B.1) (ih valid.2 ‹ExposureCoherent _› A.2 B.2)
  | contra tail ih =>
    cases source <;> cases v <;> simp only [TyArgs.Exposes] at A B <;> try contradiction
    exact .contra (A.1.symm.trans B.1) (ih valid.2 ‹ExposureCoherent _› A.2 B.2)
  | unused tail ih =>
    cases source <;> cases v <;> simp only [TyArgs.Exposes] at A B <;> try contradiction
    simp only [TyArgs.Valid] at valid
    exact .unused (ih valid ‹ExposureCoherent _› A B)
  | @inv p d as ld tail ih =>
    cases source <;> cases v <;> simp only [TyArgs.Exposes] at A B <;> try contradiction
    rename_i lo hi more q e bs rd r
    have shared := same_exposed_invariant_slot lo p q hi d e valid.2.2.1 ld rd A.1 B.1
    exact .inv shared.1 shared.2 (ih valid.2.2.2 r A.2 B.2)

private def hiddenCovDecl : EnumDecl :=
  ⟨[.covariant],[[.arrow (.param (0 : Fin 1)) .unit]]⟩

private def covOne : Assignment 1 := bothViews .int .int
private def covTwo : Assignment 1 := bothViews (.inter .int .bool) .int
private def hiddenField : AnnotationTy (Fin 1) := .arrow (.param 0) .unit
private def visibleCovType : MonoTy := .tycon 0 (.cov .int .nil)

/-- With a covariance declaration that mentions its hidden view in the
constructor payload, two coherent openings of the *same* scrutinee expose
different payload types. The narrow one cannot be used at the other type. -/
theorem covariance_hidden_view_not_determined :
    Coherent covOne ∧ Coherent covTwo ∧
    visibleCovType.Exposes (((hiddenCovDecl.result 0).toTy .producer).subst covOne) ∧
    visibleCovType.Exposes (((hiddenCovDecl.result 0).toTy .producer).subst covTwo) ∧
    ¬ Subtype ((hiddenField.toTy .producer).subst covTwo) ((hiddenField.toTy .producer).subst covOne) := by
  refine ⟨?_,?_,?_,?_,?_⟩
  · intro j
    change True ∧ True ∧ ∀ c, Guarantees c (.int : Demand) (.int : MonoTy)
    exact ⟨trivial,trivial,by intro c n q h; cases n <;> cases q <;> exact h⟩
  · intro j
    change (True ∧ True) ∧ True ∧ ∀ c, Guarantees c (.inter .int .bool : Demand) (.int : MonoTy)
    exact ⟨⟨trivial,trivial⟩,trivial,fun c n test h => Centers.inter_observes.mpr (.inl (by cases n <;> cases test <;> exact h))⟩
  · change visibleCovType.Exposes visibleCovType
    simp [visibleCovType,Ty.Exposes,Ty.Valid,TyArgs.Valid,TyArgs.Exposes]
  · change visibleCovType.Exposes visibleCovType
    simp [visibleCovType,Ty.Exposes,Ty.Valid,TyArgs.Valid,TyArgs.Exposes]
  · intro sub
    have a : Accepts CastTable.empty (.arrow .int .unit) (.arrow .int .unit) :=
      (Ground.accepts_iff (.arrow .int .unit) (.arrow .int .unit)).mp (by decide)
    have b := sub.2.2 CastTable.empty (.arrow .int .unit) a
    have forbidden : Ground.accepts (.arrow (.inter .int .bool) .unit) (.arrow .int .unit) = false := by decide
    have actual : Ground.accepts (.arrow (.inter .int .bool) .unit) (.arrow .int .unit) = true :=
      (Ground.accepts_iff _ _).mpr b
    rw [forbidden] at actual
    contradiction

#print axioms openings_agree
#print axioms covariance_hidden_view_not_determined

private def ModeAgreement {n : Nat} (x y : Assignment n) (mode : Variance) (j : Fin n) : Prop :=
  match mode with
  | .covariant => x .producer j = y .producer j
  | .contravariant => x .demand j = y .demand j
  | .invariant =>
    (∀ c k test, Probe.holdsAt c k (x .producer j) test ↔ Probe.holdsAt c k (y .producer j) test) ∧
    (∀ c k test, Probe.holdsAt c k (x .demand j) test ↔ Probe.holdsAt c k (y .demand j) test)
  | .unused => True

private def resultArgs {n : Nat} (mode : Fin n → Variance) (x : Assignment n) :
    List (Fin n) → TyArgs Empty .producer
  | [] => .nil
  | j::tail =>
    match mode j with
    | .covariant => .cov (x .producer j) (resultArgs mode x tail)
    | .contravariant => .contra (x .demand j) (resultArgs mode x tail)
    | .invariant => .inv (x .producer j) (x .demand j) (resultArgs mode x tail)
    | .unused => .unused (resultArgs mode x tail)

private theorem argumentViews {n : Nat} (mode : Fin n → Variance) (x : Assignment n)
    (indices : List (Fin n)) :
    argView x .producer (indices.map fun i => (mode i,AnnotationTy.param i)) = resultArgs mode x indices := by
  induction indices with
  | nil => rfl
  | cons j tail ih =>
    have form : (j::tail).map (fun i => (mode i,AnnotationTy.param i)) =
        (mode j,AnnotationTy.param j) :: tail.map (fun i => (mode i,AnnotationTy.param i)) := rfl
    rw [form,resultArgs]
    cases mode j
    · exact congrArg (TyArgs.cov (x .producer j)) ih
    · exact congrArg (TyArgs.contra (x .demand j)) ih
    · exact congrArg (TyArgs.inv (x .producer j) (x .demand j)) ih
    · exact congrArg TyArgs.unused ih

private theorem exposure_coh {n : Nat} (mode : Fin n → Variance) (x : Assignment n)
    (indices : List (Fin n)) (h : Coherent x) :
    ExposureCoherent (resultArgs mode x indices) := by
  induction indices with
  | nil => exact .nil
  | cons j tail ih =>
    rw [resultArgs]
    cases mode j
    · exact .cov ih
    · exact .contra ih
    · exact .inv (h j).2.2 ih
    · exact .unused ih

private theorem openingAgreement_at {n : Nat} (mode : Fin n → Variance) (x y : Assignment n)
    (indices : List (Fin n)) (h : OpeningAgreement (resultArgs mode x indices) (resultArgs mode y indices)) :
    ∀ j ∈ indices, ModeAgreement x y (mode j) j := by
  induction indices with
  | nil => intro j no; cases no
  | cons z more ih =>
    cases q : mode z
    · simp only [resultArgs,q] at h
      cases h with | cov eq rest =>
      intro j mem
      rcases List.mem_cons.mp mem with rfl | other
      · rw [q]
        exact eq
      · exact ih rest j other
    · simp only [resultArgs,q] at h
      cases h with | contra eq rest =>
      intro j mem
      rcases List.mem_cons.mp mem with rfl | other
      · rw [q]
        exact eq
      · exact ih rest j other
    · simp only [resultArgs,q] at h
      cases h with | inv lo hi rest =>
      intro j mem
      rcases List.mem_cons.mp mem with rfl | other
      · rw [q]
        exact ⟨lo,hi⟩
      · exact ih rest j other
    · simp only [resultArgs,q] at h
      cases h with | unused rest =>
      intro j mem
      rcases List.mem_cons.mp mem with rfl | other
      · rw [q]; trivial
      · exact ih rest j other

private theorem result_exposure_spine (decl : EnumDecl) (family : Nat) (x : Assignment decl.modes.length) :
    ((decl.result family).toTy .producer).subst x =
      .tycon family (resultArgs decl.modes.get x (List.finRange decl.modes.length)) := by
  change Ty.tycon family (argView x .producer (List.ofFn fun i => (decl.modes.get i,AnnotationTy.param i))) = _
  apply congrArg (Ty.tycon family)
  simpa only [List.finRange,List.map_ofFn,Function.comp_def] using
    argumentViews decl.modes.get x (List.finRange decl.modes.length)

/-- General exposed arguments of two arms at the same nominal scrutinee,
with arbitrary declared variance and without declaration well-formedness
premises. Hidden views are not identified. -/
theorem declaration_openings_agree (decl : EnumDecl) (family : Nat)
    (x y : Assignment decl.modes.length) (input : MonoTy)
    (hx : Coherent x) (hy : Coherent y)
    (A : input.Exposes (((decl.result family).toTy .producer).subst x))
    (B : input.Exposes (((decl.result family).toTy .producer).subst y)) :
    ∀ j, ModeAgreement x y (decl.modes.get j) j := by
  rw [result_exposure_spine] at A B
  let indices := List.finRange decl.modes.length
  cases input <;> try exact (False.elim A.2)
  case tycon f as =>
    have args := openings_agree A.1 (exposure_coh decl.modes.get x indices hx)
      (exposure_coh decl.modes.get y indices hy) A.2.2 B.2.2
    exact fun j => openingAgreement_at decl.modes.get x y indices args j (List.mem_finRange j)

private theorem exposed_spine_normal {source normal : TyArgs Empty .producer}
    (valid : source.Valid) (coh : ExposureCoherent normal) (shown : source.Exposes normal) :
    DeferredCase.SameSlots source normal ∧ normal.Valid := by
  induction coh generalizing source with
  | nil =>
    cases source <;> simp only [TyArgs.Exposes] at shown <;> try contradiction
    exact ⟨⟨rfl,fun _ _ _ _ => Iff.rfl⟩,trivial⟩
  | cov c ih =>
    cases source <;> simp only [TyArgs.Exposes] at shown <;> try contradiction
    obtain ⟨head,rest⟩ := shown
    cases head
    obtain ⟨agree,safe⟩ := ih valid.2 rest
    exact ⟨DeferredCase.sameSlots_cov (fun _ _ _ => Iff.rfl) agree,valid.1,safe⟩
  | contra c ih =>
    cases source <;> simp only [TyArgs.Exposes] at shown <;> try contradiction
    obtain ⟨head,rest⟩ := shown
    cases head
    obtain ⟨agree,safe⟩ := ih valid.2 rest
    exact ⟨DeferredCase.sameSlots_contra (fun _ _ _ => Iff.rfl) agree,valid.1,safe⟩
  | unused c ih =>
    cases source <;> simp only [TyArgs.Exposes] at shown <;> try contradiction
    simp only [TyArgs.Valid] at valid
    obtain ⟨agree,safe⟩ := ih valid shown
    exact ⟨DeferredCase.sameSlots_unused agree,safe⟩
  | @inv p d tail back c ih =>
    cases source <;> simp only [TyArgs.Exposes] at shown <;> try contradiction
    rename_i lo hi more
    have rel := DeferredCase.exposed_center_observations lo p hi d valid.2.2.1 back shown.1
    obtain ⟨agree,safe⟩ := ih valid.2.2.2 shown.2
    have lp : p.Valid := by
      rcases shown.1 with ⟨eq,_⟩ | ⟨lo',hi',eq,_⟩
      · exact eq ▸ valid.1
      · have hv := valid.1
        rw [eq] at hv
        exact hv.2
    have hd : d.Valid := by
      rcases shown.1 with ⟨_,eq⟩ | ⟨lo',hi',_,eq⟩
      · exact eq ▸ valid.2.1
      · have hv := valid.2.1
        rw [eq] at hv
        exact hv.2
    exact ⟨DeferredCase.sameSlots_inv (fun c n q => (rel c n q).1)
      (fun c n q => (rel c n q).2.1) agree,lp,hd,fun c n q h => (rel c n q).2.2.mpr h,safe⟩

private theorem sub_of_sameObs {a b : MonoTy} (av : a.Valid) (bv : b.Valid)
    (eq : DeferredCase.SameObservations a b) : Subtype a b :=
  ⟨av,bv,fun c _ h => ⟨av,h.2.1,fun n q test => (eq c n q).mpr (h.2.2 n q test)⟩⟩

/-- The declared type with no extra endpoint syntax has the same
observations as its actual exposing scrutinee, in all cast tables.
This step does not equate interval overlap with exposure. -/
theorem remove_exposed_interval_wrappers (decl : EnumDecl) (family : Nat)
    (x : Assignment decl.modes.length) (input : MonoTy)
    (hx : Coherent x)
    (A : input.Exposes (((decl.result family).toTy .producer).subst x)) :
    let normal := ((decl.result family).toTy .producer).subst x
    Subtype input normal ∧ Subtype normal input := by
  rw [result_exposure_spine] at A ⊢
  let a := resultArgs decl.modes.get x (List.finRange decl.modes.length)
  cases input <;> try exact (False.elim A.2)
  case tycon f as =>
    obtain ⟨iv,same,view⟩ := A
    subst f
    obtain ⟨slots,v⟩ := exposed_spine_normal iv (exposure_coh _ x _ hx) view
    have obs := DeferredCase.sameObservations_nominal family slots
    exact ⟨sub_of_sameObs iv v obs,sub_of_sameObs v iv (fun c n q => (obs c n q).symm)⟩

#print axioms remove_exposed_interval_wrappers

private def RegistryCentres {n : Nat} (modes : Fin n → Variance) (ref own : Assignment n) :
    Assignment n :=
  fun p j => match modes j with
    | .invariant => ref p j
    | _ => own p j

private theorem centres_coherent {n : Nat} (modes : Fin n → Variance) (ref own : Assignment n)
    (r : Coherent ref) (o : Coherent own) : Coherent (RegistryCentres modes ref own) := by
  intro j
  cases q : modes j <;> simp only [RegistryCentres,q] <;> first | exact r j | exact o j

private theorem centres_keep_observations {n : Nat} (modes : Fin n → Variance) (ref own : Assignment n)
    (good : ∀ j, ModeAgreement ref own (modes j) j) (p : Polarity) (j : Fin n) :
    DeferredCase.SameObservations (RegistryCentres modes ref own p j) (own p j) := by
  have g := good j
  cases q : modes j
  · simp only [RegistryCentres,q]; exact fun _ _ _ => Iff.rfl
  · simp only [RegistryCentres,q]; exact fun _ _ _ => Iff.rfl
  · simp only [RegistryCentres,q]
    rw [q] at g
    cases p
    · exact g.1
    · exact g.2
  · simp only [RegistryCentres,q]; exact fun _ _ _ => Iff.rfl

private theorem centres_give_same_result {n : Nat} (modes : Fin n → Variance) (ref own : Assignment n)
    (good : ∀ j, ModeAgreement ref own (modes j) j) (indices : List (Fin n)) :
    resultArgs modes (RegistryCentres modes ref own) indices = resultArgs modes ref indices := by
  induction indices with
  | nil => rfl
  | cons j js ih =>
    have g := good j
    cases q : modes j
    · simp only [resultArgs,q,RegistryCentres,ih]
      rw [q] at g
      exact congrArg (fun t => TyArgs.cov t (resultArgs modes ref js)) g.symm
    · simp only [resultArgs,q,RegistryCentres,ih]
      rw [q] at g
      exact congrArg (fun t => TyArgs.contra t (resultArgs modes ref js)) g.symm
    · simp only [resultArgs,q,RegistryCentres,ih]
    · simp only [resultArgs,q,ih]

private theorem substituted_valid_if_same_observations {n : Nat} (old new : Assignment n)
    (good : Coherent new) (eq : ∀ p j, DeferredCase.SameObservations (old p j) (new p j))
    {p : Polarity} (type : Ty (Fin n) p) :
    (type.subst old).Valid → (type.subst new).Valid := by
  apply Ty.rec (t := type)
    (motive_1 := fun _ ty => (ty.subst old).Valid → (ty.subst new).Valid)
    (motive_2 := fun _ as => (as.subst old).Valid → (as.subst new).Valid)
    (motive_3 := fun _ fs => (fs.subst old).Valid → (fs.subst new).Valid)
  case param =>
    intro pol j _
    cases pol
    · exact (good j).2.1
    · exact (good j).1
  case arrow => intro _ d r id' ir h; exact ⟨id' h.1,ir h.2⟩
  case union => intro a b ia ib h; exact ⟨ia h.1,ib h.2⟩
  case inter => intro a b ia ib h; exact ⟨ia h.1,ib h.2⟩
  case record => intro _ r ih; exact ih
  case tycon => intro _ f as ih; exact ih
  case cov => intro _ a tail ia it h; exact ⟨ia h.1,it h.2⟩
  case contra => intro _ a tail ia it h; exact ⟨ia h.1,it h.2⟩
  case unused => intro _ tail ih; exact ih
  case inv =>
    intro _ lo hi tail il ih it valid
    have left := DeferredCase.subst_preserves_observation_agreement old new eq lo
    have right := DeferredCase.subst_preserves_observation_agreement old new eq hi
    exact ⟨il valid.1,ih valid.2.1,
      (fun c n test h => (left c n test).mp (valid.2.2.1 c n test ((right c n test).mpr h))),
      it valid.2.2.2⟩
  case cons => intro _ k a tail ia it h; exact ⟨ia h.1,it h.2⟩
  all_goals intros; exact True.intro

private theorem exposures_reflexive {a : TyArgs Empty .producer} (h : ExposureCoherent a) :
    a.Exposes a := by
  induction h with
  | nil => simp only [TyArgs.Exposes]
  | cov c ih => simp only [TyArgs.Exposes,true_and]; exact ih
  | contra c ih => simp only [TyArgs.Exposes,true_and]; exact ih
  | unused c ih => simpa only [TyArgs.Exposes] using ih
  | inv d c ih =>
    simp only [TyArgs.Exposes]
    exact ⟨.inl ⟨trivial,trivial⟩,ih⟩

private theorem result_exposes_itself (decl : EnumDecl) (f : Nat) (x : Assignment decl.modes.length)
    (hx : Coherent x) (v : (((decl.result f).toTy .producer).subst x).Valid) :
    (((decl.result f).toTy .producer).subst x).Exposes (((decl.result f).toTy .producer).subst x) := by
  rw [result_exposure_spine] at v ⊢
  exact ⟨v,rfl,exposures_reflexive (exposure_coh _ x _ hx)⟩

private theorem exposed_family_unique {input : MonoTy} (a b : EnumDecl)
    (f g : Nat) (x : Assignment a.modes.length) (y : Assignment b.modes.length)
    (A : input.Exposes (((a.result f).toTy .producer).subst x))
    (B : input.Exposes (((b.result g).toTy .producer).subst y)) : f = g := by
  rw [result_exposure_spine] at A B
  cases input <;> try exact (False.elim A.2)
  exact A.2.1.symm.trans B.2.1

private def plainInput (decl : EnumDecl) (f : Nat) (x : Assignment decl.modes.length) : MonoTy :=
  ((decl.result f).toTy .producer).subst x

private theorem normalize_matching_arms (E : List EnumDecl) (Γ : List Binding) (decl : EnumDecl)
    (family : Nat) (x : Assignment decl.modes.length) (input : MonoTy) (out : MonoTy)
    (haveDecl : E[family]? = some decl) (hx : Coherent x) (A : input.Exposes (plainInput decl family x))
    (arms : List (Pattern × Expr)) (typed : ArmsTyping E Γ input arms out) :
    ArmsTyping E Γ (plainInput decl family x) arms out := by
  cases arms with
  | nil => exact .nil
  | cons arm rest =>
    obtain ⟨p,b⟩ := arm
    cases typed
    case cons binds body tail =>
      have next := normalize_matching_arms E Γ decl family x input out haveDecl hx A rest tail
      have exactType := remove_exposed_interval_wrappers decl family x input hx A
      rename_i locals
      cases p with
      | wildcard =>
        change locals = [] at binds
        subst locals
        exact .cons rfl body next
      | bind =>
        change locals = [input] at binds
        subst locals
        have trace := transport_context body _ (.cons (.strengthen exactType.2) (lift_context_refl Γ))
        exact .cons rfl trace next
      | ctor f tag arity =>
        change ∃ dec : EnumDecl, E[f]? = some dec ∧
          ∃ args, dec.constructors[tag]? = some args ∧ args.length = arity ∧
            ∃ own : Assignment dec.modes.length, Coherent own ∧ input.Exposes (plainInput dec f own) ∧
              locals = args.map (fun a => (a.toTy .producer).subst own) ∧ ∀ t ∈ locals, t.Valid at binds
        obtain ⟨dec,found,args,atTag,count,own,coh,B,localsEq,oldValid⟩ := binds
        have name : f = family := exposed_family_unique dec decl f family own x B A
        subst f
        have same : dec = decl := Option.some.inj (found.symm.trans haveDecl)
        subst dec
        let new := RegistryCentres decl.modes.get x own
        have agree := declaration_openings_agree decl family x own input hx coh A B
        have cn : Coherent new := centres_coherent decl.modes.get x own hx coh
        have obs (p : Polarity) (i : Fin decl.modes.length) :
            DeferredCase.SameObservations (new p i) (own p i) :=
          centres_keep_observations decl.modes.get x own agree p i
        have eq : plainInput decl family new = plainInput decl family x := by
          unfold plainInput
          rw [result_exposure_spine,result_exposure_spine]
          exact congrArg (Ty.tycon family) (centres_give_same_result decl.modes.get x own agree _)
        let before := fun a : AnnotationTy (Fin decl.modes.length) => (a.toTy .producer).subst own
        let after := fun a : AnnotationTy (Fin decl.modes.length) => (a.toTy .producer).subst new
        have sub (a : AnnotationTy (Fin decl.modes.length)) (h : a ∈ args) :
            Subtype (after a) (before a) := by
          have oldOk : (before a).Valid :=
            oldValid _ (by rw [localsEq]; exact List.mem_map_of_mem h)
          have newOk := substituted_valid_if_same_observations own new cn
            (fun p j c n q => (obs p j c n q).symm) (a.toTy .producer) oldOk
          exact sub_of_sameObs newOk oldOk
            (DeferredCase.subst_preserves_observation_agreement new own obs (a.toTy .producer))
        have opens : (plainInput decl family x).Exposes (plainInput decl family new) := by
          rw [eq]
          exact result_exposes_itself decl family x hx exactType.1.2.1
        have proof : LocalTyping E (List.map (fun a => Binding.mono (before a)) args ++ Γ) b out := by
          simpa only [localsEq,List.map_map,Function.comp_def,before] using body
        refine .cons (locals := args.map after) ?_ ?_ next
        · change ∃ dec : EnumDecl, E[family]? = some dec ∧
            ∃ params, dec.constructors[tag]? = some params ∧ params.length = arity ∧
              ∃ y : Assignment dec.modes.length, Coherent y ∧
                (plainInput decl family x).Exposes (plainInput dec family y) ∧
                List.map after args = params.map (fun a => (a.toTy .producer).subst y) ∧
                ∀ t ∈ args.map after, t.Valid
          refine ⟨decl,haveDecl,args,atTag,count,new,cn,opens,rfl,?_⟩
          intro t member
          obtain ⟨a,ha,rfl⟩ := List.mem_map.mp member
          exact (sub a ha).1
        · simpa only [List.map_map,Function.comp_def] using transport_context proof _ (lift_mono_payloads args before after sub Γ)
termination_by structural arms

/-- A case's existing nominal scrutinee can be normalized to its plain
declared type, and all constructor payloads can be interpreted in that type.
Only invariant views are replaced in an arm's assignment. Its hidden
views at covariance, contravariance and unused slots are retained. -/
theorem normalize_case_opening (E : List EnumDecl) (Γ : List Binding) (decl : EnumDecl)
    (family : Nat) (x : Assignment decl.modes.length) (input : MonoTy) (out : MonoTy)
    (haveDecl : E[family]? = some decl) (hx : Coherent x)
    (A : input.Exposes (plainInput decl family x))
    (src : Expr) (arms : List (Pattern × Expr))
    (source : LocalTyping E Γ src input) (branches : ArmsTyping E Γ input arms out) :
    LocalTyping E Γ src (plainInput decl family x) ∧
      ArmsTyping E Γ (plainInput decl family x) arms out :=
  ⟨.subsume source (remove_exposed_interval_wrappers decl family x input hx A).1,
    normalize_matching_arms E Γ decl family x input out haveDecl hx A arms branches⟩

#print axioms normalize_case_opening

private theorem normalize_case_coverage (E : List EnumDecl) (decl : EnumDecl) (family : Nat)
    (x : Assignment decl.modes.length) (input : MonoTy) (hx : Coherent x)
    (A : input.Exposes (plainInput decl family x)) (arms : List (Pattern × Expr))
    (cov : CaseCovered E input arms) :
    CaseCovered E (plainInput decl family x) arms := by
  rcases cov with default | ⟨named,found,args,shape,declared,modes,tags⟩
  · exact Or.inl default
  · subst input
    unfold plainInput at A ⊢
    rw [result_exposure_spine] at A ⊢
    obtain ⟨valid,head,atArgs⟩ := A
    cases head
    have same := (exposed_spine_normal valid (exposure_coh _ x _ hx) atArgs).1.1
    exact Or.inr ⟨_,found,_,rfl,declared,same.symm.trans modes,tags⟩

/-- In the normalized case judgment, no branch needs the written widening
around an exposed invariant center. Coverage, source syntax and the precise
type of the result are all unchanged. -/
theorem case_opening_normal_form (E : List EnumDecl) (Γ : List Binding) (decl : EnumDecl)
    (family : Nat) (x : Assignment decl.modes.length) (input : MonoTy) (out : MonoTy)
    (lookup : E[family]? = some decl) (hx : Coherent x)
    (exposure : input.Exposes (plainInput decl family x))
    (src : Expr) (arms : List (Pattern × Expr))
    (source : LocalTyping E Γ src input) (branches : ArmsTyping E Γ input arms out)
    (nonempty : arms ≠ []) (covered : CaseCovered E input arms) :
    ∃ normalized : MonoTy, normalized = plainInput decl family x ∧
      LocalTyping E Γ src normalized ∧ CaseCovered E normalized arms ∧
      ArmsTyping E Γ normalized arms out ∧ LocalTyping E Γ (.caseE src arms) out := by
  have typed := normalize_case_opening E Γ decl family x input out lookup hx exposure src arms source branches
  have shape := normalize_case_coverage E decl family x input hx exposure arms covered
  exact ⟨_,rfl,typed.1,shape,typed.2,(case_typing_iff _ _ _).mpr ⟨_,typed.1,nonempty,shape,typed.2⟩⟩

#print axioms case_opening_normal_form



/-- Every arm uses a contiguous, written-order slice of the one case-local
payload table. A zero-width slice does not introduce a lexical binding. -/
private structure ArmSlice where
  start : Nat
  width : Nat

private structure ArmRouter where
  slots : Nat
  route : Nat → Pattern → Option ArmSlice

private def viewSlots (s : ArmSlice) (vals : List MonoTy) : List MonoTy :=
  (vals.drop s.start).take s.width

private def globalSlot (s : ArmSlice) (count : Nat) (localIndex : Nat) : Nat :=
  if localIndex < s.width then s.start + localIndex else count + (localIndex-s.width)

private theorem slice_length (s : ArmSlice) (xs : List MonoTy)
    (inside : s.start+s.width ≤ xs.length) :
    (viewSlots s xs).length = s.width := by
  rw [viewSlots,List.length_take,List.length_drop]
  apply Nat.min_eq_left
  omega

private theorem globalSlot_read (s : ArmSlice) (vals outer : List MonoTy)
    (inside : s.start+s.width ≤ vals.length) (j : Nat) :
    (vals++outer)[globalSlot s vals.length j]? = (viewSlots s vals ++ outer)[j]? := by
  have len := slice_length s vals inside
  by_cases hj : j < s.width
  · have other : s.start+j < vals.length := by omega
    have small : j < (viewSlots s vals).length := len.symm ▸ hj
    rw [globalSlot,ite_eq_left hj,List.getElem?_append_left other,List.getElem?_append_left small,
      viewSlots,List.getElem?_take,ite_eq_left hj,List.getElem?_drop]
  · have small : (viewSlots s vals).length ≤ j := by omega
    rw [globalSlot,ite_eq_right hj,List.getElem?_append_right (Nat.le_add_right ..),
      List.getElem?_append_right small,len,Nat.add_sub_cancel_left]

private def routeShares {n : Nat} (s : ArmSlice) (count : Nat) (xs : Shares n) : Shares n :=
  xs.map fun a => (globalSlot s count a.1,a.2)

private def routeArm (s : ArmSlice) (count : Nat) (r : LResult) : LResult :=
  ⟨r.1,routeShares s count r.2⟩

private theorem routeShares_iff {n : Nat} (s : ArmSlice) (vals outer : List MonoTy)
    (inside : s.start+s.width ≤ vals.length) (x : Assignment n) (xs : Shares n) :
    checkShares (vals++outer) x (routeShares s vals.length xs) ↔
      checkShares (viewSlots s vals ++ outer) x xs := by
  constructor
  · intro h a ha
    have out := h (globalSlot s vals.length a.1,a.2) (List.mem_map.mpr ⟨a,ha,rfl⟩)
    rwa [globalSlot_read s vals outer inside a.1] at out
  · intro h a ha
    obtain ⟨b,seen,rfl⟩ := List.mem_map.mp ha
    have out := h b seen
    rwa [← globalSlot_read s vals outer inside b.1] at out

/-- This separates emission from the nominal rule. The payload table is
shared, but each pattern uses only its own lexical prefix. -/
private inductive FixedArms (E : List EnumDecl) (Γ : List Binding)
    (router : ArmRouter) (vals : List MonoTy) (t : MonoTy) :
    Nat → List (Pattern × Expr) → Prop where
  | nil {off} : FixedArms E Γ router vals t off []
  | cons {off p b rest s} : router.route (rest.length+off) p = some s →
      LocalTyping E ((viewSlots s vals).map Binding.mono ++ Γ) b t →
      FixedArms E Γ router vals t off rest →
      FixedArms E Γ router vals t off ((p,b)::rest)

private def FitsArmExact (E : List EnumDecl) (Γ : World) (router : ArmRouter)
    (off : Nat) (arms : List (Pattern × Expr)) (r : LResult) : Prop :=
  (∀ i v vals (x : Assignment r.1.packet.parameters),
    vals.length = router.slots → ValidWorld Γ i v → (∀ t ∈ vals, t.Valid) →
    Coherent x → Rows x r.1.packet.bounds → (r.1.packet.body.subst x).Valid →
    (∀ c, checkNeeds c i x r.1.demands) → checkShares (vals++v) x r.2 →
    FixedArms E (Γ i v) router vals (r.1.packet.body.subst x) off arms) ∧
  (∀ i v vals t, vals.length = router.slots → ValidWorld Γ i v → (∀ t ∈ vals, t.Valid) →
    FixedArms E (Γ i v) router vals t off arms →
    ∃ x : Assignment r.1.packet.parameters, Coherent x ∧ Rows x r.1.packet.bounds ∧
      checkNeeds CastTable.empty i x r.1.demands ∧ checkShares (vals++v) x r.2 ∧
      Subtype (r.1.packet.body.subst x) t)

private theorem fitSingle_arms {E : List EnumDecl} {Γ : World} {body : Expr} {pat : Pattern}
    {router : ArmRouter} {off : Nat} {s : ArmSlice} {r : LResult}
    (found : router.route off pat = some s) (slice : s.start+s.width ≤ router.slots)
    (proof : EExact E (payloadWorld s.width Γ) body r) :
    FitsArmExact E Γ router off [(pat,body)] (routeArm s router.slots r) := by
  have payload (vals : List MonoTy) (eq : vals.length = router.slots)
      (good : ∀ t ∈ vals, t.Valid) : ∀ t ∈ viewSlots s vals, t.Valid := by
    intro t hit
    exact good t (List.mem_of_mem_drop (List.mem_of_mem_take hit))
  have width (vals : List MonoTy) (eq : vals.length = router.slots) :
      (viewSlots s vals).length = s.width := slice_length s vals (eq.symm ▸ slice)
  constructor
  · intro i v vals x n iv valid coh rows tval checks shares
    let payloadTypes := viewSlots s vals
    have size : payloadTypes.length = s.width := width vals n
    have ctx := payloadWorld_apply Γ i v payloadTypes
    have ok := payloadWorld_valid Γ i v payloadTypes iv (payload vals n valid)
    rw [size] at ctx ok
    have f := (routeShares_iff s vals v (n.symm ▸ slice) x r.2)
    have sh : checkShares (vals++v) x (routeShares s vals.length r.2) := by
      rw [n]
      exact shares
    have got := proof.1 i (payloadTypes++v) x ok coh rows tval checks (f.mp sh)
    rw [ctx] at got
    exact .cons (by simpa only [List.length_nil,Nat.zero_add] using found) got .nil
  · intro i v vals t n iv valid typed
    cases typed
    case cons body tail same =>
      have same' := same
      simp only [List.length_nil,Nat.zero_add] at same' 
      cases Option.some.inj (same'.symm.trans found)
      let payloadTypes := viewSlots s vals
      have size : payloadTypes.length = s.width := width vals n
      have ctx := payloadWorld_apply Γ i v payloadTypes
      have ok := payloadWorld_valid Γ i v payloadTypes iv (payload vals n valid)
      rw [size] at ctx ok
      have read := ctx.symm ▸ body
      obtain ⟨x,c,rw,needs,sh,below⟩ := proof.2 i (payloadTypes++v) t ok read
      have f := (routeShares_iff s vals v (n.symm ▸ slice) x r.2)
      have sh' := f.mpr sh
      rw [n] at sh'
      exact ⟨x,c,rw,needs,sh',below⟩

private theorem fixed_widen {E : List EnumDecl} {Γ : List Binding}
    {router : ArmRouter} {vals : List MonoTy} {off : Nat} {arms : List (Pattern × Expr)} {a b : MonoTy}
    (h : FixedArms E Γ router vals a off arms) (v : Subtype a b) :
    FixedArms E Γ router vals b off arms := by
  induction h with
  | nil => exact .nil
  | cons found typed tail ih => exact .cons found (.subsume typed v) ih

private theorem fixed_append {E : List EnumDecl} {Γ : List Binding}
    {router : ArmRouter} {vals : List MonoTy} {a b : List (Pattern × Expr)} {off : Nat} {t : MonoTy}
    (h : FixedArms E Γ router vals t (b.length+off) a) (k : FixedArms E Γ router vals t off b) :
    FixedArms E Γ router vals t off (a++b) := by
  induction h with
  | nil => exact k
  | @cons p e rest s found typed tail ih =>
    have ht : (rest++b).length+off = rest.length+(b.length+off) := by
      simp only [List.length_append,Nat.add_assoc]
    exact .cons (ht.symm ▸ found) typed ih

private theorem fixed_split {E : List EnumDecl} {Γ : List Binding}
    {router : ArmRouter} {vals : List MonoTy} {pat : Pattern} {body : Expr}
    {rest : List (Pattern × Expr)} {off : Nat} {t : MonoTy}
    (h : FixedArms E Γ router vals t off ((pat,body)::rest)) :
    FixedArms E Γ router vals t (rest.length+off) [(pat,body)] ∧ FixedArms E Γ router vals t off rest := by
  cases h
  case cons typed tail found =>
    exact ⟨.cons (by simpa only [List.length_nil,Nat.zero_add] using found) typed .nil,tail⟩

private theorem fitJoin_arms {E : List EnumDecl} {Γ : World} {router : ArmRouter}
    {pat : Pattern} {body : Expr} {as : List (Pattern × Expr)} {a b : LResult}
    (f : FitsArmExact E Γ router as.length [(pat,body)] a) (g : FitsArmExact E Γ router 0 as b) :
    FitsArmExact E Γ router 0 ((pat,body)::as) (armJoin a b) := by
  constructor
  · intro i v vals x n ok qv coh rows ready all sh
    change Assignment (a.1.packet.parameters+b.1.packet.parameters) at x
    have eq := armValue_split a b x
    have bound := Eq.mp (congrArg (fun t : MonoTy => t.Valid) eq) ready
    have fact (c : CastTable) := (armNeeds_split a b x c i).mp (all c)
    obtain ⟨l,r⟩ := (armRows_split a b x).mp rows
    obtain ⟨ls,rs⟩ := (armShares_split a b x (vals++v)).mp sh
    have t1 := f.1 i v vals _ n ok qv (via_coherent _ _ coh) l bound.1 (fun c => (fact c).1) ls
    have t2 := g.1 i v vals _ n ok qv (via_coherent _ _ coh) r bound.2 (fun c => (fact c).2) rs
    let u := a.1.packet.body.subst (via (armJoinL a b) x)
    let v' := b.1.packet.body.subst (via (armJoinR a b) x)
    have all : FixedArms E (Γ i v) router vals (.union u v') 0 ([(pat,body)]++as) :=
      fixed_append (fixed_widen t1 (DeferredCase.left_below_join u v' bound.1 bound.2))
        (fixed_widen t2 (DeferredCase.right_below_join u v' bound.1 bound.2))
    exact Eq.mpr (congrArg (fun t => FixedArms E (Γ i v) router vals t 0 ((pat,body)::as)) eq) all
  · intro i v vals t n ok qv typed
    obtain ⟨fa,fb⟩ := fixed_split typed
    obtain ⟨xa,ca,ra,na,sha,ba⟩ := f.2 i v vals t n ok qv fa
    obtain ⟨xb,cb,rb,nb,shb,bb⟩ := g.2 i v vals t n ok qv fb
    let x : Assignment (a.1.packet.parameters+b.1.packet.parameters) := LambdaReads.joined xa xb
    have lx : via (armJoinL a b) x = xa := joined_left xa xb
    have rx : via (armJoinR a b) x = xb := joined_right xa xb
    refine ⟨x,LambdaReads.joined_coherent xa xb ca cb,?_,?_,?_,?_⟩
    · exact (armRows_split a b x).mpr (by rw [lx,rx]; exact ⟨ra,rb⟩)
    · exact (armNeeds_split a b x CastTable.empty i).mpr (by rw [lx,rx]; exact ⟨na,nb⟩)
    · exact (armShares_split a b x (vals++v)).mpr (by rw [lx,rx]; exact ⟨sha,shb⟩)
    · apply Eq.mpr (congrArg (fun u : MonoTy => Subtype u t) (armValue_split a b x))
      rw [lx,rx]
      exact (DeferredCase.subtype_union_iff _ _ _).mpr ⟨ba,bb⟩



/-- A finite shared telescope for the scrutinee and the written pattern-table
entries. Each branch's own parameters stay disjoint from this telescope. -/
private structure CaseTemplate where
  size : Nat
  root : Ty (Fin size) .producer
  slots : List (Ty (Fin size) .producer)
  rows : List (Bound (Fin size))
  route : Nat → Pattern → Option ArmSlice

private abbrev CaseTemplate.router (h : CaseTemplate) : ArmRouter := ⟨h.slots.length,h.route⟩
private abbrev CaseTemplate.types (h : CaseTemplate) (x : Assignment h.size) : List MonoTy :=
  h.slots.map (Ty.subst x)
private abbrev CaseTemplate.input (h : CaseTemplate) (x : Assignment h.size) : MonoTy :=
  h.root.subst x

/-- The only obligations of a concrete pattern telescope. This refers to the
frozen case judgment, not a solver or an already accepted inference result. -/
private def TemplateExact (E : List EnumDecl) (h : CaseTemplate) (arms : List (Pattern × Expr)) : Prop :=
  (∀ x : Assignment h.size, Coherent x → Rows x h.rows → (h.input x).Valid →
    (∀ t ∈ h.types x, t.Valid) ∧ CaseCovered E (h.input x) arms ∧
      ∀ Γ out, FixedArms E Γ h.router (h.types x) out 0 arms → ArmsTyping E Γ (h.input x) arms out) ∧
  (∀ Γ inp out, inp.Valid → CaseCovered E inp arms → ArmsTyping E Γ inp arms out →
    ∃ x : Assignment h.size, Coherent x ∧ Rows x h.rows ∧ Subtype inp (h.input x) ∧
      (∀ t ∈ h.types x, t.Valid) ∧ FixedArms E Γ h.router (h.types x) out 0 arms)

private abbrev caseCount (s a : LResult) (h : CaseTemplate) :=
  s.1.packet.parameters+a.1.packet.parameters+h.size

private abbrev caseSrc (s a : LResult) (h : CaseTemplate) :
    Fin s.1.packet.parameters → Fin (caseCount s a h) :=
  Application.left h.size ∘ Application.left a.1.packet.parameters
private abbrev caseBody (s a : LResult) (h : CaseTemplate) :
    Fin a.1.packet.parameters → Fin (caseCount s a h) :=
  Application.left h.size ∘ Application.right s.1.packet.parameters
private abbrev caseHeader (s a : LResult) (h : CaseTemplate) :
    Fin h.size → Fin (caseCount s a h) :=
  Application.right (s.1.packet.parameters+a.1.packet.parameters)
private abbrev armInputs (s a : LResult) (h : CaseTemplate) :
    List (Ty (Fin (caseCount s a h)) .producer) :=
  h.slots.map (Application.rename (caseHeader s a h))
private abbrev armInputsRefs (s a : LResult) (h : CaseTemplate) : Shares (caseCount s a h) :=
  renameShares (caseBody s a h) a.2

private def closeRouted (s a : LResult) (h : CaseTemplate) : LResult :=
  ⟨⟨⟨caseCount s a h,
      .subtype (Application.rename (caseSrc s a h) s.1.packet.body)
        (Application.rename (caseHeader s a h) h.root) ::
        (s.1.packet.bounds.map (Application.mapBound (caseSrc s a h)) ++
         a.1.packet.bounds.map (Application.mapBound (caseBody s a h)) ++
         h.rows.map (Application.mapBound (caseHeader s a h))) ++
          armAliasRows (armInputs s a h) (armInputsRefs s a h),
      Application.rename (caseBody s a h) a.1.packet.body⟩,
    renameNeeds (caseSrc s a h) s.1.demands ++ renameNeeds (caseBody s a h) a.1.demands⟩,
    renameShares (caseSrc s a h) s.2 ++ armOuterAliases (armInputs s a h) (armInputsRefs s a h)⟩

private theorem armInputs_subst (s a : LResult) (h : CaseTemplate)
    (x : Assignment (caseCount s a h)) :
    (armInputs s a h).map (Ty.subst x) = h.types (via (caseHeader s a h) x) := by
  simp only [List.map_map, Function.comp_def]
  apply List.map_congr_left
  intro t _
  exact Application.subst_rename (caseHeader s a h) x t

private theorem closeRouted_split (s a : LResult) (h : CaseTemplate)
    (x : Assignment (caseCount s a h)) (i : List Demand) (v : List MonoTy) (c : CastTable) :
    Rows x (closeRouted s a h).1.packet.bounds ∧
      checkNeeds c i x (closeRouted s a h).1.demands ∧ checkShares v x (closeRouted s a h).2 ↔
    let xs := via (caseSrc s a h) x
    let xa := via (caseBody s a h) x
    let xh := via (caseHeader s a h) x
    Subtype (s.1.packet.body.subst xs) (h.input xh) ∧ Rows xh h.rows ∧
    (Rows xs s.1.packet.bounds ∧ checkNeeds c i xs s.1.demands ∧ checkShares v xs s.2) ∧
    (Rows xa a.1.packet.bounds ∧ checkNeeds c i xa a.1.demands ∧
      checkShares (h.types xh ++ v) xa a.2) := by
  simp only [closeRouted,rows_cons,rows_append,via_rows,Centers.Holds,Application.subst_rename,
    checkNeeds_append,checkNeeds_via,checkShares_append,checkShares_via]
  have form := (armAliasRows_exact (armInputs s a h) (armInputsRefs s a h) x v)
  rw [armInputs_subst,checkShares_via] at form
  constructor
  · rintro ⟨⟨⟨sub,⟨⟨sr,ar⟩,hr⟩⟩,payloadRows⟩,⟨sn,an⟩,ss,as⟩
    exact ⟨sub,hr,⟨sr,sn,ss⟩,ar,an,form.mp ⟨payloadRows,as⟩⟩
  · rintro ⟨sub,hr,⟨sr,sn,ss⟩,ar,an,as⟩
    obtain ⟨payloadRows,other⟩ := form.mpr as
    exact ⟨⟨⟨sub,⟨⟨sr,ar⟩,hr⟩⟩,payloadRows⟩,⟨sn,an⟩,ss,other⟩

private def combineCase {s a : LResult} {h : CaseTemplate}
    (x : Assignment s.1.packet.parameters) (y : Assignment a.1.packet.parameters)
    (z : Assignment h.size) : Assignment (caseCount s a h) :=
  LambdaReads.joined (LambdaReads.joined x y) z

private theorem combineCase_s {s a : LResult} {h : CaseTemplate}
    (x : Assignment s.1.packet.parameters) (y : Assignment a.1.packet.parameters)
    (z : Assignment h.size) : via (caseSrc s a h) (combineCase (s := s) (a := a) (h := h) x y z) = x := by
  funext p j
  change LambdaReads.joined (LambdaReads.joined x y) z p
    (Application.left h.size (Application.left a.1.packet.parameters j)) = x p j
  rw [LambdaReads.joined_left,LambdaReads.joined_left]

private theorem combineCase_a {s a : LResult} {h : CaseTemplate}
    (x : Assignment s.1.packet.parameters) (y : Assignment a.1.packet.parameters)
    (z : Assignment h.size) : via (caseBody s a h) (combineCase (s := s) (a := a) (h := h) x y z) = y := by
  funext p j
  change LambdaReads.joined (LambdaReads.joined x y) z p
    (Application.left h.size (Application.right s.1.packet.parameters j)) = y p j
  rw [LambdaReads.joined_left,LambdaReads.joined_right]

private theorem combineCase_h {s a : LResult} {h : CaseTemplate}
    (x : Assignment s.1.packet.parameters) (y : Assignment a.1.packet.parameters)
    (z : Assignment h.size) : via (caseHeader s a h) (combineCase (s := s) (a := a) (h := h) x y z) = z :=
  joined_right (LambdaReads.joined x y) z

private theorem closeRouted_exact {E : List EnumDecl} {Γ : World} {src : Expr}
    {s a : LResult} {h : CaseTemplate} {arms : List (Pattern × Expr)}
    (input : EExact E Γ src s) (armsPack : FitsArmExact E Γ h.router 0 arms a)
    (telescope : TemplateExact E h arms) (notEmpty : arms ≠ []) :
    EExact E Γ (.caseE src arms) (closeRouted s a h) := by
  constructor
  · intro i v x iv coh rows valid needs links
    change Assignment (caseCount s a h) at x
    have decomp (c : CastTable) := (closeRouted_split s a h x i v c).mp ⟨rows,needs c,links⟩
    obtain ⟨sub,hr,⟨sr,_,ss⟩,ar,_,ars⟩ := decomp CastTable.empty
    have raw := input.1 i v _ iv (via_coherent _ _ coh) sr sub.1 (fun c => (decomp c).2.2.1.2.1) ss
    obtain ⟨ok,covered,build⟩ := telescope.1 _ (via_coherent _ _ coh) hr sub.2.1
    change ((Application.rename (caseBody s a h) a.1.packet.body).subst x).Valid at valid
    rw [Application.subst_rename] at valid
    have result := armsPack.1 i v _ _ (List.length_map ..) iv ok (via_coherent _ _ coh)
      ar valid (fun c => (decomp c).2.2.2.2.1) ars
    apply (case_typing_iff src arms _).mpr
    refine ⟨_,.subsume raw sub,notEmpty,covered,?_⟩
    have out := build _ _ result
    change ArmsTyping E _ _ _ ((Application.rename (caseBody s a h) a.1.packet.body).subst x)
    rwa [Application.subst_rename]
  · intro i v t iv typed
    obtain ⟨q,source,ne,covers,branches⟩ := (case_typing_iff src arms t).mp typed
    obtain ⟨xs,sc,sr,sn,ss,sub⟩ := input.2 i v q iv source
    obtain ⟨xh,hc,hr,csub,hv,branches⟩ := telescope.2 (Γ i v) q t sub.2.1 covers branches
    obtain ⟨xa,ac,ar,an,ars,ab⟩ := armsPack.2 i v _ t (List.length_map ..) iv hv branches
    let x : Assignment (caseCount s a h) := combineCase (s := s) (a := a) (h := h) xs xa xh
    have xl : via (caseSrc s a h) x = xs := combineCase_s _ _ _
    have xr : via (caseBody s a h) x = xa := combineCase_a _ _ _
    have xh' : via (caseHeader s a h) x = xh := combineCase_h _ _ _
    have all := (closeRouted_split s a h x i v CastTable.empty).mpr (by
      dsimp only
      rw [xl,xr,xh']
      exact ⟨subTrans sub csub,hr,⟨sr,sn,ss⟩,ar,an,ars⟩)
    refine ⟨x,LambdaReads.joined_coherent _ _ (LambdaReads.joined_coherent _ _ sc ac) hc,all.1,all.2.1,all.2.2,?_⟩
    change Subtype ((Application.rename (caseBody s a h) a.1.packet.body).subst x) t
    rw [Application.subst_rename]
    change Subtype (a.1.packet.body.subst (via (caseBody s a h) x)) t
    rwa [xr]

#print axioms routeShares_iff
#print axioms fitSingle_arms
#print axioms fitJoin_arms
#print axioms closeRouted_exact

private def AllRouted (h : ArmRouter) : List (Pattern × Expr) → Prop
  | [] => True
  | (p,_)::as => (∃ s,h.route as.length p = some s ∧ s.start+s.width ≤ h.slots) ∧ AllRouted h as

private theorem AllRouted.cons {h : ArmRouter} {p : Pattern} {body : Expr}
    {as : List (Pattern × Expr)} {s : ArmSlice}
    (read : h.route as.length p = some s) (width : s.start+s.width ≤ h.slots)
    (tail : AllRouted h as) : AllRouted h ((p,body)::as) :=
  ⟨⟨s,read,width⟩,tail⟩

private def plainCaseTemplate : CaseTemplate :=
  ⟨1,.param 0,[.param 0],[],fun _ p => (plainArmWidth p).map fun k => ⟨0,k⟩⟩

private theorem plain_routed_default {as : List (Pattern × Expr)}
    (well : AllRouted plainCaseTemplate.router as) (nonEmpty : as ≠ []) :
    ArmDefault as := by
  cases as with
  | nil => exact (nonEmpty rfl).elim
  | cons a as =>
    obtain ⟨p,e⟩ := a
    obtain ⟨s,got,_⟩ := well.1
    refine ⟨(p,e),.head _,?_⟩
    cases p with
    | bind => rfl
    | wildcard => rfl
    | ctor f k l => cases got

private theorem plain_fixed_sound {E : List EnumDecl} {Γ : List Binding} {q t : MonoTy}
    {as : List (Pattern × Expr)} (given : FixedArms E Γ plainCaseTemplate.router [q] t 0 as) :
    ArmsTyping E Γ q as t := by
  induction given with
  | nil => exact .nil
  | @cons p body tail s found typed h ih =>
    cases p with
    | wildcard =>
      have eq : s = ⟨0,0⟩ := Option.some.inj found.symm
      subst s
      exact .cons (pattern := .wildcard) (locals := []) rfl typed ih
    | bind =>
      have eq : s = ⟨0,1⟩ := Option.some.inj found.symm
      subst s
      exact .cons (pattern := .bind) (locals := [q]) rfl typed ih
    | ctor f tag arity => cases found

private theorem plain_fixed_complete {E : List EnumDecl} {Γ : List Binding} {q t : MonoTy}
    {as : List (Pattern × Expr)} (good : AllRouted plainCaseTemplate.router as)
    (typed : ArmsTyping E Γ q as t) :
    FixedArms E Γ plainCaseTemplate.router [q] t 0 as := by
  induction as with
  | nil => exact .nil
  | cons a rest ih =>
    obtain ⟨p,e⟩ := a
    obtain ⟨s,get,hs⟩ := good.1
    have enough := good.2
    cases typed
    case cons bind head tail =>
      have nt := ih enough tail
      cases p with
      | wildcard =>
        have nilTypes : _ = ([] : List MonoTy) := bind
        rw [nilTypes] at head
        exact .cons (s := ⟨0,0⟩) rfl head nt
      | bind =>
        have oneType : _ = [q] := bind
        rw [oneType] at head
        exact .cons (s := ⟨0,1⟩) rfl head nt
      | ctor f k n => cases get

private theorem plain_template_exact (E : List EnumDecl) {as : List (Pattern × Expr)}
    (good : AllRouted plainCaseTemplate.router as) (nonEmpty : as ≠ []) :
    TemplateExact E plainCaseTemplate as := by
  constructor
  · intro x coh rows ok
    have valid : (x .producer ⟨0,by decide⟩).Valid := ok
    refine ⟨?_,.inl (plain_routed_default good nonEmpty),fun _ _ h => plain_fixed_sound h⟩
    intro t hit
    have hitVal : t ∈ [x .producer ⟨0,by decide⟩] := hit
    cases List.mem_singleton.mp hitVal
    exact valid
  · intro Γ inp out v covered typed
    let x := oneValue inp
    refine ⟨x,oneValue_coh inp v,(fun _ h => (List.not_mem_nil h).elim),subRefl inp v,?_,?_⟩
    · intro t hit
      have hitVal : t ∈ [inp] := hit
      cases List.mem_singleton.mp hitVal
      exact v
    · exact plain_fixed_complete good typed

#print axioms plain_template_exact



private def familyInArms : List (Pattern × Expr) → Option Nat
  | [] => none
  | (.ctor f _ _,_)::_ => some f
  | _::tail => familyInArms tail

private def payloadOffset {α : Type} (groups : List (List α)) (tag : Nat) : Nat :=
  ((groups.take tag).flatten).length

private theorem payloadOffset_inside {α : Type} {groups : List (List α)} {k : Nat} {args : List α}
    (atTag : groups[k]? = some args) :
    payloadOffset groups k + args.length ≤ groups.flatten.length := by
  induction groups generalizing k with
  | nil => cases k <;> simp at atTag
  | cons a tail ih =>
    cases k with
    | zero =>
      cases Option.some.inj atTag
      simp [payloadOffset,List.flatten_cons]
    | succ k =>
      change tail[k]? = some args at atTag
      have last := ih atTag
      simp only [payloadOffset,List.take_succ_cons,List.flatten_cons,List.length_append] at last ⊢
      omega

private theorem payloadSlice {α : Type} {groups : List (List α)} {k : Nat} {args : List α}
    (atTag : groups[k]? = some args) :
    (groups.flatten.drop (payloadOffset groups k)).take args.length = args := by
  induction groups generalizing k with
  | nil => cases k <;> simp at atTag
  | cons a tail ih =>
    cases k with
    | zero =>
      cases Option.some.inj atTag
      exact List.take_left
    | succ k =>
      change tail[k]? = some args at atTag
      simp only [payloadOffset,List.take_succ_cons,List.flatten_cons,List.length_append,List.drop_append,
        List.drop_of_length_le (Nat.le_add_right ..),List.nil_append,Nat.add_sub_cancel_left]
      exact ih atTag

private def nominalCover (f : Nat) (d : EnumDecl) (as : List (Pattern × Expr)) : Bool :=
  as.any (fun arm => writtenDefault arm.1) ||
    (List.range d.constructors.length).all (fun tag => as.any (fun arm => writtenTag f tag arm.1))

private def PayloadBinds (E : List EnumDecl) (inp : MonoTy)
    (p : Pattern) (vals : List MonoTy) : Prop :=
  match p with
  | .wildcard => vals = []
  | .bind => vals = [inp]
  | .ctor fam tag arity =>
    ∃ d : EnumDecl, E[fam]? = some d ∧
      ∃ args, d.constructors[tag]? = some args ∧ args.length = arity ∧
        ∃ x : Assignment d.modes.length, Coherent x ∧ inp.Exposes (plainInput d fam x) ∧
          vals = args.map (fun a => (a.toTy .producer).subst x) ∧ ∀ t ∈ vals, t.Valid

private def SelectedFamily (f : Nat) (as : List (Pattern × Expr)) : Prop :=
  ∃ tag arity body, (Pattern.ctor f tag arity,body) ∈ as

private theorem familyInArms_some {as : List (Pattern × Expr)} {f : Nat}
    (got : familyInArms as = some f) : SelectedFamily f as := by
  induction as with
  | nil => cases got
  | cons a rest ih =>
    obtain ⟨p,b⟩ := a
    cases p with
    | ctor g tag arity =>
      have same : g = f := Option.some.inj got
      subst g
      exact ⟨tag,arity,b,.head _⟩
    | wildcard =>
      obtain ⟨tag,arity,b,seen⟩ := ih got
      exact ⟨tag,arity,b,.tail _ seen⟩
    | bind =>
      obtain ⟨tag,arity,b,seen⟩ := ih got
      exact ⟨tag,arity,b,.tail _ seen⟩

private theorem memberPayload {E : List EnumDecl} {Γ : List Binding} {inp out : MonoTy}
    {as : List (Pattern × Expr)} (h : ArmsTyping E Γ inp as out) (p : Pattern) (e : Expr)
    (seen : (p,e) ∈ as) : ∃ locals, PayloadBinds E inp p locals := by
  induction as with
  | nil => cases seen
  | cons arm rest ih =>
    obtain ⟨pat,b⟩ := arm
    cases h
    case cons bind head tail =>
      rcases List.mem_cons.mp seen with eq | other
      · obtain ⟨a,b⟩ := Prod.mk.inj eq
        subst p
        cases pat <;> exact ⟨_,bind⟩
      · exact ih tail other

private theorem selected_opens {E : List EnumDecl} {Γ : List Binding} {f : Nat} {d : EnumDecl}
    {inp out : MonoTy} {as : List (Pattern × Expr)} (lookup : E[f]? = some d)
    (chosen : SelectedFamily f as) (h : ArmsTyping E Γ inp as out) :
    ∃ x : Assignment d.modes.length, Coherent x ∧ inp.Exposes (plainInput d f x) := by
  obtain ⟨tag,arity,body,seen⟩ := chosen
  obtain ⟨vs,bindings⟩ := memberPayload h _ _ seen
  obtain ⟨decl,here,args,atTag,len,x,coh,opened,rest⟩ := bindings
  have same : decl = d := Option.some.inj (here.symm.trans lookup)
  subst decl
  exact ⟨x,coh,opened⟩

/-- A covariant name exposes the union of the independent producer views.
A contravariant name exposes the intersection of the demand views. These
aggregates retain each arm's ability to choose its hidden view independently. -/
private def covAggregate {α : Type} (base : α) : List α → Ty α .producer
  | [] => .param base
  | j::tail => .union (.param j) (covAggregate base tail)

private def contraAggregate {α : Type} (base : α) : List α → Ty α .demand
  | [] => .param base
  | j::tail => .inter (.param j) (contraAggregate base tail)

private theorem covAggregate_iff {m : Nat} (x : Assignment m) (base : Fin m) (ks : List (Fin m))
    (c : CastTable) (n : Nat) (q : Probe) :
    Probe.holdsAt c n ((covAggregate base ks).subst x) q ↔
      ∀ j ∈ base::ks, Probe.holdsAt c n (x .producer j) q := by
  induction ks with
  | nil => simp [covAggregate,Ty.subst]
  | cons j tail ih =>
    change Probe.holdsAt c n (.union (x .producer j) ((covAggregate base tail).subst x)) q ↔ _
    rw [Centers.union_observes,ih]
    constructor
    · rintro ⟨a,b⟩ i m
      rcases List.mem_cons.mp m with rfl | m
      · exact b _ (.head _)
      · rcases List.mem_cons.mp m with rfl | m
        · exact a
        · exact b _ (.tail _ m)
    · intro h
      refine ⟨h _ (.tail _ (.head _)),?_⟩
      intro i m
      rcases List.mem_cons.mp m with rfl | m
      · exact h _ (.head _)
      · exact h _ (.tail _ (.tail _ m))

private theorem contraAggregate_iff {m : Nat} (x : Assignment m) (base : Fin m) (ks : List (Fin m))
    (c : CastTable) (n : Nat) (q : Probe) :
    Probe.holdsAt c n ((contraAggregate base ks).subst x) q ↔
      ∃ j ∈ base::ks, Probe.holdsAt c n (x .demand j) q := by
  induction ks with
  | nil => simp [contraAggregate,Ty.subst]
  | cons j tail ih =>
    change Probe.holdsAt c n (.inter (x .demand j) ((contraAggregate base tail).subst x)) q ↔ _
    rw [Centers.inter_observes,ih]
    constructor
    · rintro (a | ⟨i,m,b⟩)
      · exact ⟨j,.tail _ (.head _),a⟩
      · rcases List.mem_cons.mp m with rfl | m
        · exact ⟨_,.head _,b⟩
        · exact ⟨i,.tail _ (.tail _ m),b⟩
    · rintro ⟨i,m,b⟩
      rcases List.mem_cons.mp m with rfl | m
      · exact .inr ⟨_,.head _,b⟩
      · rcases List.mem_cons.mp m with rfl | m
        · exact .inl b
        · exact .inr ⟨i,.tail _ m,b⟩

private theorem covAggregate_valid {m : Nat} {x : Assignment m}
    (coh : Coherent x) (base : Fin m) (ks : List (Fin m)) :
    ((covAggregate base ks).subst x).Valid := by
  induction ks with
  | nil => exact (coh base).2.1
  | cons k tail ih => exact ⟨(coh k).2.1,ih⟩

private theorem contraAggregate_valid {m : Nat} {x : Assignment m}
    (coh : Coherent x) (base : Fin m) (ks : List (Fin m)) :
    ((contraAggregate base ks).subst x).Valid := by
  induction ks with
  | nil => exact (coh base).1
  | cons k tail ih => exact ⟨(coh k).1,ih⟩

private def spliceViews {k m : Nat} (modes : Fin k → Variance)
    (base own : Fin k → Fin m) (pool : List (Fin k → Fin m)) :
    (p : Polarity) → Fin k → Ty (Fin m) p
  | .producer,j => match modes j with
    | .covariant => covAggregate (base j) (pool.map (· j))
    | .invariant => .param (base j)
    | _ => .param (own j)
  | .demand,j => match modes j with
    | .contravariant => contraAggregate (base j) (pool.map (· j))
    | .invariant => .param (base j)
    | _ => .param (own j)

private def spliceAssignment {k m : Nat} (modes : Fin k → Variance)
    (base own : Fin k → Fin m) (pool : List (Fin k → Fin m)) (x : Assignment m) :
    Assignment k :=
  fun p i => (spliceViews modes base own pool p i).subst x

private theorem splice_coherent {k m : Nat} (modes : Fin k → Variance)
    (base own : Fin k → Fin m) (pool : List (Fin k → Fin m)) (x : Assignment m)
    (coh : Coherent x) (entry : own ∈ base::pool) :
    Coherent (spliceAssignment modes base own pool x) := by
  intro i
  have ownMem : own i ∈ base i :: pool.map (· i) :=
    List.mem_map_of_mem (f := fun f => f i) entry
  cases v : modes i with
  | covariant =>
    simp only [spliceAssignment,spliceViews,v,Ty.subst]
    exact ⟨(coh (own i)).1,covAggregate_valid coh _ _,fun c n q h =>
      (coh (own i)).2.2 c n q ((covAggregate_iff x _ _ c n q).mp h _ ownMem)⟩
  | contravariant =>
    simp only [spliceAssignment,spliceViews,v,Ty.subst]
    exact ⟨contraAggregate_valid coh _ _,(coh (own i)).2.1,fun c n q h =>
      (contraAggregate_iff x _ _ c n q).mpr ⟨own i,ownMem,(coh (own i)).2.2 c n q h⟩⟩
  | invariant => simp only [spliceAssignment,spliceViews,v,Ty.subst]; exact coh (base i)
  | unused => simp only [spliceAssignment,spliceViews,v,Ty.subst]; exact coh (own i)

private theorem splice_result {k m : Nat} (modes : Fin k → Variance)
    (base own : Fin k → Fin m) (pool : List (Fin k → Fin m)) (x : Assignment m)
    (js : List (Fin k)) :
    resultArgs modes (spliceAssignment modes base own pool x) js =
      resultArgs modes (spliceAssignment modes base base pool x) js := by
  induction js with
  | nil => rfl
  | cons j js ih =>
    cases v : modes j <;> simp only [resultArgs,spliceAssignment,spliceViews,v,ih]

private theorem splice_keeps_payload_observations {k m : Nat} (modes : Fin k → Variance)
    (base own : Fin k → Fin m) (pool : List (Fin k → Fin m)) (x : Assignment m)
    (agree : ∀ emb ∈ base::pool, ∀ j, ModeAgreement (via base x) (via emb x) (modes j) j)
    (memObs : own ∈ base::pool) :
    ∀ p j, DeferredCase.SameObservations (spliceAssignment modes base own pool x p j) (x p (own j)) := by
  intro p j
  cases v : modes j with
  | covariant =>
    cases p with
    | producer =>
      intro c n q
      simp only [spliceAssignment,spliceViews,v]
      rw [covAggregate_iff]
      have forms (i) (hit : i ∈ base j :: pool.map (· j)) : x .producer i = x .producer (base j) := by
        change i ∈ (base::pool).map (· j) at hit
        obtain ⟨f,seen,rfl⟩ := List.mem_map.mp hit
        have z := agree f seen j
        rw [v] at z
        exact z.symm
      have self := agree own memObs j
      rw [v] at self
      change x .producer (base j) = x .producer (own j) at self
      constructor
      · intro h
        rw [← self]
        exact h _ (.head _)
      · intro h i hit
        rwa [forms _ hit,self]
    | demand => simp only [spliceAssignment,spliceViews,v,Ty.subst]; exact fun _ _ _ => Iff.rfl
  | contravariant =>
    cases p with
    | producer => simp only [spliceAssignment,spliceViews,v,Ty.subst]; exact fun _ _ _ => Iff.rfl
    | demand =>
      intro c n q
      simp only [spliceAssignment,spliceViews,v]
      rw [contraAggregate_iff]
      have forms (i) (hit : i ∈ base j :: pool.map (· j)) : x .demand i = x .demand (base j) := by
        change i ∈ (base::pool).map (· j) at hit
        obtain ⟨f,seen,rfl⟩ := List.mem_map.mp hit
        have z := agree f seen j
        rw [v] at z
        exact z.symm
      have self := agree own memObs j
      rw [v] at self
      change x .demand (base j) = x .demand (own j) at self
      constructor
      · rintro ⟨i,hit,b⟩
        rwa [forms _ hit,self] at b
      · intro h
        exact ⟨base j,.head _,self.symm ▸ h⟩
  | invariant =>
    have z := agree own memObs j
    rw [v] at z
    cases p with
    | producer =>
      simp only [spliceAssignment,spliceViews,v,Ty.subst]
      exact fun c n q => z.1 c n q
    | demand =>
      simp only [spliceAssignment,spliceViews,v,Ty.subst]
      exact fun c n q => z.2 c n q
  | unused => cases p <;> simp only [spliceAssignment,spliceViews,v,Ty.subst] <;> exact fun _ _ _ => Iff.rfl

#print axioms splice_coherent
#print axioms splice_result
#print axioms splice_keeps_payload_observations



/-- A telescope block for each written arm (right-to-left) and a separate
reference block. Positions, not tags or source shapes, select a block. -/
private def enumBlock {k m : Nat} (i : Fin (k+1)) (j : Fin m) : Fin ((k+1)*m) :=
  ⟨i.val*m+j.val, calc
    i.val*m+j.val < (i.val+1)*m := by rw [Nat.add_mul, Nat.one_mul]; omega
    _ ≤ (k+1)*m := Nat.mul_le_mul_right m (by omega)⟩

private def baseBlock (k m : Nat) : Fin m → Fin ((k+1)*m) := enumBlock (Fin.last k)

private def blockPool (k m : Nat) : List (Fin m → Fin ((k+1)*m)) :=
  List.ofFn (fun i : Fin k => enumBlock i.castSucc)

private def blockIndex {k m : Nat} (j : Fin ((k+1)*m)) : Fin (k+1) :=
  ⟨j.val/m,Nat.div_lt_of_lt_mul (Nat.mul_comm (k+1) m ▸ j.isLt)⟩

private def blockOffset {k m : Nat} (j : Fin ((k+1)*m)) : Fin m :=
  ⟨j.val%m,by
    have lt : j.val < (k+1)*m := j.isLt
    have pos : 0 < m := Nat.pos_of_ne_zero (fun hm => by
      have absurd : j.val < 0 := (show (k+1)*m = 0 by simp [hm]) ▸ lt
      exact Nat.not_lt_zero _ absurd)
    exact Nat.mod_lt _ pos⟩

private def packBlocks {k m : Nat} (xs : Fin (k+1) → Assignment m) :
    Assignment ((k+1)*m) :=
  fun p j => xs (blockIndex j) p (blockOffset j)

private theorem packBlocks_read {k m : Nat} (xs : Fin (k+1) → Assignment m)
    (i : Fin (k+1)) : via (enumBlock i) (packBlocks xs) = xs i := by
  funext p j
  have pos : 0 < m := Nat.zero_lt_of_lt j.isLt
  have hi : blockIndex (enumBlock i j) = i := by
    apply Fin.ext
    change (i.val*m+j.val)/m = i.val
    rw [Nat.add_comm,Nat.mul_comm i.val m,Nat.add_mul_div_left _ _ pos,Nat.div_eq_of_lt j.isLt,Nat.zero_add]
  have hj : blockOffset (enumBlock i j) = j := by
    apply Fin.ext
    change (i.val*m+j.val)%m = j.val
    rw [Nat.add_comm,Nat.mul_comm i.val m,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt j.isLt]
  change xs (blockIndex (enumBlock i j)) p (blockOffset (enumBlock i j)) = xs i p j
  rw [hi,hj]

private theorem packBlocks_coherent {k m : Nat} (xs : Fin (k+1) → Assignment m)
    (h : ∀ i, Coherent (xs i)) : Coherent (packBlocks xs) :=
  fun j => h (blockIndex j) (blockOffset j)

private theorem reverse_head_at {α : Type} (pre tail : List α) (a : α) :
    (pre++a::tail).reverse[tail.length]? = some a := by
  rw [List.reverse_append,List.reverse_cons,List.append_assoc]
  rw [List.getElem?_append_right (by simp),List.length_reverse,Nat.sub_self]
  rfl

private def declArmArgs (f : Nat) (d : EnumDecl) : Pattern → Option (List (AnnotationTy (Fin d.modes.length)))
  | .wildcard | .bind => some []
  | .ctor g tag arity => do
    let args ← d.constructors[tag]?
    if g = f ∧ args.length = arity then some args else none

private def mixedGroup (f : Nat) (d : EnumDecl) (as : List (Pattern × Expr))
    (i : Fin as.length) : List (Ty (Fin ((as.length+1)*d.modes.length)) .producer) :=
  let item := as.reverse.get ⟨i.val,by simpa only [List.length_reverse] using i.isLt⟩
  let args := (declArmArgs f d item.1).getD []
  let view := spliceViews d.modes.get (baseBlock as.length d.modes.length)
    (enumBlock i.castSucc) (blockPool as.length d.modes.length)
  args.map (fun a => (a.toTy .producer).subst view)

private def mixedGroups (f : Nat) (d : EnumDecl) (as : List (Pattern × Expr)) :=
  List.ofFn (mixedGroup f d as)

private def mixedSlots (f : Nat) (d : EnumDecl) (as : List (Pattern × Expr)) :=
  let view := spliceViews d.modes.get (baseBlock as.length d.modes.length)
    (baseBlock as.length d.modes.length) (blockPool as.length d.modes.length)
  ((d.result f).toTy .producer).subst view :: (mixedGroups f d as).flatten

private def mixedRoute (f : Nat) (d : EnumDecl) (as : List (Pattern × Expr))
    (remaining : Nat) : Pattern → Option ArmSlice
  | .wildcard => some ⟨0,0⟩
  | .bind => some ⟨0,1⟩
  | .ctor g tag arity =>
    (declArmArgs f d (.ctor g tag arity)).map (fun args =>
      ⟨1+payloadOffset (mixedGroups f d as) remaining,args.length⟩)

private def mixedTemplate (f : Nat) (d : EnumDecl) (as : List (Pattern × Expr)) : CaseTemplate :=
  ⟨(as.length+1)*d.modes.length,
    ((d.result f).toTy .producer).subst
      (spliceViews d.modes.get (baseBlock as.length d.modes.length)
        (baseBlock as.length d.modes.length) (blockPool as.length d.modes.length)),
    mixedSlots f d as,(mixedSlots f d as).map (fun t => .subtype t t),mixedRoute f d as⟩

private theorem mixed_types_valid {f : Nat} {d : EnumDecl} {as : List (Pattern × Expr)}
    (x : Assignment (mixedTemplate f d as).size) :
    Rows x (mixedTemplate f d as).rows ↔ ∀ t ∈ (mixedTemplate f d as).types x, t.Valid := by
  constructor
  · intro h t mem
    obtain ⟨u,inSlot,rfl⟩ := List.mem_map.mp mem
    exact (h (.subtype u u) (List.mem_map_of_mem inSlot)).1
  · intro h r mem
    obtain ⟨u,inSlot,rfl⟩ := List.mem_map.mp mem
    exact subRefl _ (h _ (List.mem_map_of_mem inSlot))

private theorem mixed_group_at {f : Nat} {d : EnumDecl} {as : List (Pattern × Expr)}
    {i : Nat} {a : Pattern × Expr} {args : List (AnnotationTy (Fin d.modes.length))}
    (seen : as.reverse[i]? = some a) (get : declArmArgs f d a.1 = some args) :
    ∃ h : i < as.length, (mixedGroups f d as)[i]? =
      some (args.map fun a => (a.toTy .producer).subst
        (spliceViews d.modes.get (baseBlock as.length d.modes.length)
          (enumBlock (⟨i,h⟩ : Fin as.length).castSucc) (blockPool as.length d.modes.length))) := by
  obtain ⟨localLt,_⟩ := List.getElem?_eq_some_iff.mp seen
  have iLt : i < as.length := by simpa only [List.length_reverse] using localLt
  refine ⟨iLt,?_⟩
  rw [mixedGroups,List.getElem?_ofFn, dite_eq_left iLt]
  unfold mixedGroup
  have item : as.reverse.get ⟨i,by simpa only [List.length_reverse] using iLt⟩ = a :=
    Option.some.inj ((List.getElem?_eq_getElem _).symm.trans seen)
  simp only [item,get,Option.getD_some]

private theorem mixed_slice {f : Nat} {d : EnumDecl} {as : List (Pattern × Expr)}
    {i : Nat} {a : Pattern × Expr} {args : List (AnnotationTy (Fin d.modes.length))}
    (x : Assignment (mixedTemplate f d as).size)
    (seen : as.reverse[i]? = some a) (get : declArmArgs f d a.1 = some args) :
    ∃ h : i < as.length, viewSlots ⟨1+payloadOffset (mixedGroups f d as) i,args.length⟩
      ((mixedTemplate f d as).types x) = args.map
        (fun a => (a.toTy .producer).subst
          (spliceAssignment d.modes.get (baseBlock as.length d.modes.length)
            (enumBlock (⟨i,h⟩ : Fin as.length).castSucc) (blockPool as.length d.modes.length) x)) := by
  obtain ⟨h,atBlock⟩ := mixed_group_at seen get
  refine ⟨h,?_⟩
  have len : (args.map fun a => (a.toTy .producer).subst
        (spliceViews d.modes.get (baseBlock as.length d.modes.length)
          (enumBlock (⟨i,h⟩ : Fin as.length).castSucc) (blockPool as.length d.modes.length))).length =
      args.length := List.length_map ..
  have cut := payloadSlice atBlock
  rw [len] at cut
  simp only [viewSlots,CaseTemplate.types,mixedTemplate,mixedSlots,List.map_cons]
  rw [Nat.add_comm 1,List.drop_succ_cons,← List.map_drop,← List.map_take,cut,List.map_map,Function.comp_def]
  apply List.map_congr_left
  intro ann _
  exact Application.subst_comp _ _ _

private theorem mixed_type_input (f : Nat) (d : EnumDecl) (as : List (Pattern × Expr))
    (x : Assignment (mixedTemplate f d as).size) :
    (mixedTemplate f d as).input x =
      plainInput d f (spliceAssignment d.modes.get (baseBlock as.length d.modes.length)
        (baseBlock as.length d.modes.length) (blockPool as.length d.modes.length) x) :=
  Application.subst_comp _ _ _

#print axioms packBlocks_read
#print axioms mixed_slice



private theorem resultArgs_modeList {n : Nat} (mode : Fin n → Variance)
    (x : Assignment n) (ks : List (Fin n)) :
    (resultArgs mode x ks).modes = ks.map mode := by
  induction ks with
  | nil => rfl
  | cons j ks ih =>
    cases h : mode j <;> simp only [resultArgs,h,TyArgs.modes,ih,List.map_cons]

private theorem mixedCover_exact (E : List EnumDecl) (f : Nat) (d : EnumDecl)
    (as : List (Pattern × Expr)) (x : Assignment d.modes.length)
    (lookup : E[f]? = some d) (coverage : nominalCover f d as = true) :
    CaseCovered E (plainInput d f x) as := by
  rcases Bool.or_eq_true_iff.mp coverage with deflt | tags
  · exact .inl (List.any_eq_true.mp deflt)
  · unfold plainInput
    rw [result_exposure_spine]
    refine .inr ⟨f,d,_,rfl,lookup,?_,?_⟩
    · rw [resultArgs_modeList]
      apply List.ext_getElem
      · simp [List.finRange]
      · intro n valid expected
        simp only [List.getElem_map,List.getElem_finRange]
        rfl
    · intro t within
      exact List.any_eq_true.mp (List.all_eq_true.mp tags t (List.mem_range.mpr within))

private theorem declArmArgs_ctor {f g tag arity : Nat} {d : EnumDecl}
    {args : List (AnnotationTy (Fin d.modes.length))}
    (atArgs : declArmArgs f d (.ctor g tag arity) = some args) :
    d.constructors[tag]? = some args ∧ g = f ∧ args.length = arity := by
  unfold declArmArgs at atArgs
  obtain ⟨xs,atTag,h⟩ := Option.bind_eq_some_iff.mp atArgs
  split at h
  next condition =>
    cases Option.some.inj h
    exact ⟨atTag,condition.1,condition.2⟩
  next => contradiction

private theorem mixed_first (f : Nat) (d : EnumDecl) (full : List (Pattern × Expr))
    (x : Assignment (mixedTemplate f d full).size) :
    viewSlots ⟨0,1⟩ ((mixedTemplate f d full).types x) = [(mixedTemplate f d full).input x] := by
  rfl

private theorem block_mem (k m : Nat) (j : Fin k) :
    enumBlock j.castSucc ∈ baseBlock k m :: blockPool k m :=
  .tail _ (List.mem_ofFn.mpr ⟨j,rfl⟩)

private theorem mixed_fixed_sound {E : List EnumDecl} {Γ : List Binding}
    {f : Nat} {d : EnumDecl} {full : List (Pattern × Expr)} {out : MonoTy}
    (lookup : E[f]? = some d)
    (x : Assignment (mixedTemplate f d full).size)
    (coh : Coherent x) (valid : ((mixedTemplate f d full).input x).Valid)
    (pvalid : ∀ t ∈ (mixedTemplate f d full).types x, t.Valid)
    (as : List (Pattern × Expr))
    (tailOf : ∃ pre, full = pre++as)
    (h : FixedArms E Γ (mixedTemplate f d full).router ((mixedTemplate f d full).types x) out 0 as) :
    ArmsTyping E Γ ((mixedTemplate f d full).input x) as out := by
  induction h with
  | nil => exact .nil
  | @cons p body tail s found typed rest ih =>
    obtain ⟨pre,eq⟩ := tailOf
    have nTail := ih ⟨pre ++ [(p,body)],by rw [List.append_assoc]; exact eq⟩
    have address : full.reverse[tail.length]? = some (p,body) := by
      rw [eq]; exact reverse_head_at pre tail _
    cases p with
    | wildcard =>
      have same : s = ⟨0,0⟩ := (Option.some.inj found).symm
      subst s
      exact .cons (pattern := .wildcard) (locals := []) rfl typed nTail
    | bind =>
      have same : s = ⟨0,1⟩ := (Option.some.inj found).symm
      subst s
      rw [mixed_first f d full x] at typed
      exact .cons (pattern := .bind) (locals := [(mixedTemplate f d full).input x]) rfl typed nTail
    | ctor g tag arity =>
      change (declArmArgs f d (.ctor g tag arity)).map _ = some s at found
      obtain ⟨args,argGet,rfl⟩ := Option.map_eq_some_iff.mp found
      obtain ⟨atTag,same,len⟩ := declArmArgs_ctor argGet
      subst g
      obtain ⟨jLt,vs⟩ := mixed_slice x address argGet
      let j : Fin full.length := ⟨tail.length,jLt⟩
      let base := baseBlock full.length d.modes.length
      let pool := blockPool full.length d.modes.length
      let own := spliceAssignment d.modes.get base (enumBlock j.castSucc) pool x
      let ref := spliceAssignment d.modes.get base base pool x
      have cx := splice_coherent d.modes.get base base pool x coh (.head _)
      have cy := splice_coherent d.modes.get base (enumBlock j.castSucc) pool x coh (block_mem _ _ j)
      have sameResult : plainInput d f own = plainInput d f ref := by
        unfold plainInput
        rw [result_exposure_spine,result_exposure_spine]
        exact congrArg (Ty.tycon f) (splice_result _ _ _ _ _ _)
      have exposes : ((mixedTemplate f d full).input x).Exposes (plainInput d f own) := by
        rw [mixed_type_input] at valid ⊢
        rw [sameResult]
        exact result_exposes_itself d f ref cx valid
      let locals := args.map fun a => (a.toTy .producer).subst own
      have good : ∀ t ∈ locals, t.Valid := by
        intro t hit
        apply pvalid
        have hv := List.mem_of_mem_take (l := (((mixedTemplate f d full).types x).drop
          (1+payloadOffset (mixedGroups f d full) tail.length))) (show t ∈
            viewSlots ⟨1+payloadOffset (mixedGroups f d full) tail.length,args.length⟩
              ((mixedTemplate f d full).types x) by rw [vs]; exact hit)
        exact List.mem_of_mem_drop hv
      have b : PayloadBinds E ((mixedTemplate f d full).input x) (.ctor f tag arity) locals :=
        ⟨d,lookup,args,atTag,len,own,cy,exposes,rfl,good⟩
      simp only [Nat.add_zero,vs] at typed
      exact .cons (pattern := .ctor f tag arity) (locals := locals) b typed nTail

private theorem memberArm {E : List EnumDecl} {Γ : List Binding} {inp out : MonoTy}
    {as : List (Pattern × Expr)} (h : ArmsTyping E Γ inp as out)
    (p : Pattern) (e : Expr) (seen : (p,e) ∈ as) :
    ∃ locals, PayloadBinds E inp p locals ∧ LocalTyping E (locals.map Binding.mono ++ Γ) e out := by
  induction as with
  | nil => cases seen
  | cons arm rest ih =>
    obtain ⟨q,b⟩ := arm
    cases h
    case cons binds typed tail =>
      rcases List.mem_cons.mp seen with eq | other
      · obtain ⟨a,b⟩ := Prod.mk.inj eq
        subst p
        subst e
        cases q <;> exact ⟨_,binds,typed⟩
      · exact ih tail other

private def WitnessBody (E : List EnumDecl) (Γ : List Binding) (f : Nat) (d : EnumDecl)
    (inp out : MonoTy) (x : Assignment d.modes.length) (a : Pattern × Expr) : Prop :=
  match a.1 with
  | .wildcard => LocalTyping E Γ a.2 out
  | .bind => LocalTyping E (.mono inp::Γ) a.2 out
  | .ctor g tag arity =>
    g = f ∧ ∃ args, d.constructors[tag]? = some args ∧ args.length = arity ∧
      (∀ t ∈ args.map (fun arg => (arg.toTy .producer).subst x), t.Valid) ∧
      LocalTyping E ((args.map (fun arg => (arg.toTy .producer).subst x)).map Binding.mono ++ Γ) a.2 out

private theorem choose_arm_views {E : List EnumDecl} {Γ : List Binding} {f : Nat} {d : EnumDecl}
    {as : List (Pattern × Expr)} {inp out : MonoTy}
    (lookup : E[f]? = some d) (ref : Assignment d.modes.length)
    (cr : Coherent ref) (opened : inp.Exposes (plainInput d f ref))
    (typed : ArmsTyping E Γ inp as out) (a : Pattern × Expr) (mem : a ∈ as) :
    ∃ own : Assignment d.modes.length, Coherent own ∧ inp.Exposes (plainInput d f own) ∧
      WitnessBody E Γ f d inp out own a := by
  obtain ⟨pat,e⟩ := a
  obtain ⟨locs,b,t⟩ := memberArm typed pat e mem
  cases pat with
  | wildcard =>
    have h : locs = [] := b
    subst locs
    exact ⟨ref,cr,opened,t⟩
  | bind =>
    have h : locs = [inp] := b
    subst locs
    exact ⟨ref,cr,opened,t⟩
  | ctor g tag arity =>
    obtain ⟨decl,hD,args,hT,len,y,cy,op,eq,hv⟩ := b
    have same := exposed_family_unique d decl f g ref y opened op
    subst g
    have declSame := Option.some.inj (hD.symm.trans lookup)
    subst decl
    rw [eq] at hv t
    exact ⟨y,cy,op,rfl,args,hT,len,hv,t⟩

#print axioms mixed_fixed_sound
#print axioms choose_arm_views

private def indexedArm (as : List (Pattern × Expr)) (j : Fin as.length) : Pattern × Expr :=
  as.reverse.get ⟨j.val, by simpa only [List.length_reverse] using j.isLt⟩

private theorem indexedArm_seen (as : List (Pattern × Expr)) (j : Fin as.length) :
    as.reverse[j.val]? = some (indexedArm as j) :=
  List.getElem?_eq_getElem _

private theorem indexedArm_in (as : List (Pattern × Expr)) (j : Fin as.length) :
    indexedArm as j ∈ as :=
  List.mem_reverse.mp (List.get_mem _ _)

private def blockChoices {k n : Nat} (ref : Assignment n) (ys : Fin k → Assignment n) :
    Fin (k+1) → Assignment n :=
  fun i => if h : i.val < k then ys ⟨i.val,h⟩ else ref

private theorem blockChoices_base {k n : Nat} (ref : Assignment n) (ys : Fin k → Assignment n) :
    blockChoices ref ys (Fin.last k) = ref := by
  simp [blockChoices]

private theorem blockChoices_arm {k n : Nat} (ref : Assignment n) (ys : Fin k → Assignment n)
    (j : Fin k) : blockChoices ref ys j.castSucc = ys j := by
  simp [blockChoices,j.isLt]

private theorem agreement_pack {k : Nat} {d : EnumDecl} {f : Nat} {inp : MonoTy}
    (ref : Assignment d.modes.length) (ys : Fin k → Assignment d.modes.length)
    (cr : Coherent ref) (r : inp.Exposes (plainInput d f ref))
    (all : ∀ j, Coherent (ys j) ∧ inp.Exposes (plainInput d f (ys j))) :
    let x := packBlocks (blockChoices ref ys)
    ∀ emb ∈ baseBlock k d.modes.length :: blockPool k d.modes.length, ∀ j,
      ModeAgreement (via (baseBlock k d.modes.length) x) (via emb x) (d.modes.get j) j := by
  let choices := blockChoices ref ys
  let x := packBlocks choices
  have base : via (baseBlock k d.modes.length) x = ref :=
    (packBlocks_read _ _).trans (blockChoices_base _ _)
  change ∀ emb ∈ baseBlock k d.modes.length :: blockPool k d.modes.length, ∀ j,
    ModeAgreement (via (baseBlock k d.modes.length) x) (via emb x) (d.modes.get j) j
  intro emb mem j
  change ModeAgreement (via (baseBlock k d.modes.length) x) (via emb x) (d.modes.get j) j
  rw [base]
  rcases List.mem_cons.mp mem with eq | other
  · subst emb
    rw [base]
    exact declaration_openings_agree d f ref ref inp cr cr r r j
  · obtain ⟨arm,rfl⟩ := List.mem_ofFn.mp other
    have own : via (enumBlock arm.castSucc) x = ys arm :=
      (packBlocks_read _ _).trans (blockChoices_arm _ _ arm)
    rw [own]
    exact declaration_openings_agree d f ref (ys arm) inp cr (all arm).1 r (all arm).2 j

private theorem mixed_fixed_complete {E : List EnumDecl} {Γ : List Binding}
    {f : Nat} {d : EnumDecl} {full : List (Pattern × Expr)} {inp out : MonoTy}
    (ref : Assignment d.modes.length) (ys : Fin full.length → Assignment d.modes.length)
    (typed : ∀ j, WitnessBody E Γ f d inp out (ys j) (indexedArm full j))
    (x : Assignment (mixedTemplate f d full).size)
    (packed : x = packBlocks (blockChoices ref ys))
    (coh : Coherent x)
    (agree : ∀ emb ∈ baseBlock full.length d.modes.length :: blockPool full.length d.modes.length, ∀ j,
        ModeAgreement (via (baseBlock full.length d.modes.length) x) (via emb x) (d.modes.get j) j)
    (sub : Subtype ((mixedTemplate f d full).input x) inp)
    (as : List (Pattern × Expr))
    (tailOf : ∃ pre, full = pre++as)
    (h : AllRouted (mixedTemplate f d full).router as) :
    FixedArms E Γ (mixedTemplate f d full).router ((mixedTemplate f d full).types x) out 0 as := by
  induction as with
  | nil => exact .nil
  | cons a tail ih =>
    obtain ⟨p,body⟩ := a
    obtain ⟨pre,eq⟩ := tailOf
    have nTail := ih ⟨pre++[(p,body)], by rw [List.append_assoc]; exact eq⟩ h.2
    obtain ⟨s,found,inside⟩ := h.1
    have addr : full.reverse[tail.length]? = some (p,body) := by rw [eq]; exact reverse_head_at pre tail _
    obtain ⟨localLt,_⟩ := List.getElem?_eq_some_iff.mp addr
    have jLt : tail.length < full.length := by simpa only [List.length_reverse] using localLt
    let j : Fin full.length := ⟨tail.length,jLt⟩
    have item : indexedArm full j = (p,body) :=
      Option.some.inj ((indexedArm_seen full j).symm.trans addr)
    have localWitness := typed j
    rw [item] at localWitness
    cases p with
    | wildcard =>
      have same : s = ⟨0,0⟩ := (Option.some.inj found).symm
      subst s
      exact .cons found localWitness nTail
    | bind =>
      have same : s = ⟨0,1⟩ := (Option.some.inj found).symm
      subst s
      apply FixedArms.cons found _ nTail
      rw [mixed_first f d full x]
      exact transport_context localWitness _ (.cons (.strengthen sub) (lift_context_refl Γ))
    | ctor g tag arity =>
      change (declArmArgs f d (.ctor g tag arity)).map _ = some s at found
      obtain ⟨args,got,rfl⟩ := Option.map_eq_some_iff.mp found
      have ⟨argAt,family,len⟩ := declArmArgs_ctor got
      obtain ⟨same,oldArgs,atTag,oldLen,oldOK,oldBody⟩ := localWitness
      have eqArgs := Option.some.inj (atTag.symm.trans argAt)
      subst oldArgs
      obtain ⟨jLt',slice⟩ := mixed_slice x addr got
      let base := baseBlock full.length d.modes.length
      let e := enumBlock (m := d.modes.length) j.castSucc
      let pool := blockPool full.length d.modes.length
      let new := spliceAssignment d.modes.get base e pool x
      have cx := splice_coherent d.modes.get base e pool x coh (block_mem _ _ j)
      have own : via e x = ys j := by
        rw [packed]
        exact (packBlocks_read _ _).trans (blockChoices_arm _ _ j)
      have obs := splice_keeps_payload_observations d.modes.get base e pool x agree (block_mem _ _ j)
      change ∀ p i, DeferredCase.SameObservations (new p i) (via e x p i) at obs
      rw [own] at obs
      have compatible (a : AnnotationTy (Fin d.modes.length)) (ha : a ∈ args) :
          Subtype ((a.toTy .producer).subst new) ((a.toTy .producer).subst (ys j)) := by
        have old := oldOK _ (List.mem_map_of_mem ha)
        have safe := substituted_valid_if_same_observations (ys j) new cx
          (fun p i c n q => (obs p i c n q).symm) (a.toTy .producer) old
        exact sub_of_sameObs safe old (DeferredCase.subst_preserves_observation_agreement _ _ obs _)
      apply FixedArms.cons (by change (declArmArgs f d (.ctor g tag arity)).map _ = _; rw [got]; rfl)
        _ nTail
      simp only [Nat.add_zero,slice]
      simpa only [List.map_map,Function.comp_def] using
        transport_context (by simpa only [List.map_map,Function.comp_def] using oldBody) _
          (lift_mono_payloads args
            (fun a => (a.toTy .producer).subst (ys j))
            (fun a => (a.toTy .producer).subst new) compatible Γ)

private theorem packed_payloads_valid {E : List EnumDecl} {Γ : List Binding}
    {f : Nat} {d : EnumDecl} {as : List (Pattern × Expr)} {inp out : MonoTy}
    (ref : Assignment d.modes.length) (ys : Fin as.length → Assignment d.modes.length)
    (typed : ∀ j, WitnessBody E Γ f d inp out (ys j) (indexedArm as j))
    (x : Assignment (mixedTemplate f d as).size)
    (packed : x = packBlocks (blockChoices ref ys))
    (coh : Coherent x)
    (agree : ∀ emb ∈ baseBlock as.length d.modes.length :: blockPool as.length d.modes.length, ∀ j,
        ModeAgreement (via (baseBlock as.length d.modes.length) x) (via emb x) (d.modes.get j) j)
    (vr : ((mixedTemplate f d as).input x).Valid) :
    ∀ t ∈ (mixedTemplate f d as).types x, t.Valid := by
  intro t hit
  simp only [CaseTemplate.types,mixedTemplate,mixedSlots,List.map_cons] at hit
  rcases List.mem_cons.mp hit with eq | other
  · subst t
    exact vr
  · obtain ⟨expr,inFlat,rfl⟩ := List.mem_map.mp other
    obtain ⟨group,whereGroup,inside⟩ := List.mem_flatten.mp inFlat
    obtain ⟨j,rfl⟩ := List.mem_ofFn.mp whereGroup
    let base := baseBlock as.length d.modes.length
    let e := enumBlock (m := d.modes.length) j.castSucc
    let pool := blockPool as.length d.modes.length
    let new := spliceAssignment d.modes.get base e pool x
    have cx := splice_coherent d.modes.get base e pool x coh (block_mem _ _ j)
    have own : via e x = ys j := by
      rw [packed]
      exact (packBlocks_read _ _).trans (blockChoices_arm _ _ j)
    have obs := splice_keeps_payload_observations d.modes.get base e pool x agree (block_mem _ _ j)
    change ∀ p i, DeferredCase.SameObservations (new p i) (via e x p i) at obs
    rw [own] at obs
    let arm := indexedArm as j
    have typedAt : WitnessBody E Γ f d inp out (ys j) arm := typed j
    change expr ∈ ((declArmArgs f d arm.1).getD []).map (fun a =>
      (a.toTy .producer).subst (spliceViews d.modes.get base e pool)) at inside
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp inside
    have sourceValid : ((a.toTy .producer).subst (ys j)).Valid := by
      obtain ⟨p,b⟩ := arm
      cases p with
      | wildcard | bind => cases ha
      | ctor g tag arity =>
        obtain ⟨same,args,h,len,hv,body⟩ := typedAt
        subst g
        have get : declArmArgs f d (.ctor f tag arity) = some args := by
          simp [declArmArgs,h,len]
        change a ∈ (declArmArgs f d (.ctor f tag arity)).getD [] at ha
        rw [get] at ha
        exact hv _ (List.mem_map_of_mem ha)
    have compose := Application.subst_comp
      (spliceViews d.modes.get base e pool) x (a.toTy .producer)
    rw [compose]
    exact substituted_valid_if_same_observations (ys j) new cx (fun p i c n q => (obs p i c n q).symm) (a.toTy .producer) sourceValid

private theorem mixed_nominal_template_exact (E : List EnumDecl) (f : Nat) (d : EnumDecl)
    (as : List (Pattern × Expr))
    (lookup : E[f]? = some d)
    (selected : SelectedFamily f as) (coverage : nominalCover f d as = true)
    (route : AllRouted (mixedTemplate f d as).router as) :
    TemplateExact E (mixedTemplate f d as) as := by
  constructor
  · intro x cx rows valid
    have safe := (mixed_types_valid x).mp rows
    refine ⟨safe,?_,?_⟩
    · rw [mixed_type_input f d as x]
      exact mixedCover_exact E f d as _ lookup coverage
    · intro Γ out tv
      exact mixed_fixed_sound lookup x cx valid safe as ⟨[],rfl⟩ tv
  · intro Γ inp out valid covered typed
    obtain ⟨ref,cr,opened⟩ := selected_opens lookup selected typed
    have per (j : Fin as.length) := choose_arm_views lookup ref cr opened typed
      (indexedArm as j) (indexedArm_in as j)
    let ys := fun j => Classical.choose (per j)
    have witnesses (j : Fin as.length) := Classical.choose_spec (per j)
    let x : Assignment (mixedTemplate f d as).size := packBlocks (blockChoices ref ys)
    have coherent : Coherent x := packBlocks_coherent _ (fun j => by
      by_cases h : j.val < as.length
      · have z : Coherent (ys ⟨j.val,h⟩) := (witnesses _).1
        simpa only [blockChoices,dite_eq_left h] using z
      · simp only [blockChoices,dite_eq_right h]; exact cr)
    have agree := agreement_pack ref ys cr opened (fun j => ⟨(witnesses j).1,(witnesses j).2.1⟩)
    let base := baseBlock as.length d.modes.length
    let pool := blockPool as.length d.modes.length
    let new := spliceAssignment d.modes.get base base pool x
    have cy := splice_coherent d.modes.get base base pool x coherent (.head _)
    have hb : via base x = ref := (packBlocks_read _ _).trans (blockChoices_base _ _)
    have ob := splice_keeps_payload_observations d.modes.get base base pool x agree (.head _)
    change ∀ p j, DeferredCase.SameObservations (new p j) (via base x p j) at ob
    rw [hb] at ob
    have old := remove_exposed_interval_wrappers d f ref inp cr opened
    have safe := substituted_valid_if_same_observations ref new cy
      (fun p j c n q => (ob p j c n q).symm) ((d.result f).toTy .producer) old.1.2.1
    have obs := DeferredCase.subst_preserves_observation_agreement new ref ob ((d.result f).toTy .producer)
    have left : Subtype inp ((mixedTemplate f d as).input x) := by
      rw [mixed_type_input f d as x]
      exact subTrans old.1
        (sub_of_sameObs old.1.2.1 safe (fun c n q => (obs c n q).symm))
    have right : Subtype ((mixedTemplate f d as).input x) inp := by
      rw [mixed_type_input f d as x]
      exact subTrans (sub_of_sameObs safe old.1.2.1 obs) old.2
    have bodies (j) : WitnessBody E Γ f d inp out (ys j) (indexedArm as j) := (witnesses j).2.2
    have vs := packed_payloads_valid ref ys bodies x rfl coherent agree left.2.1
    exact ⟨x,coherent,(mixed_types_valid x).mpr vs,left,vs,
      mixed_fixed_complete ref ys bodies x rfl coherent agree right as ⟨[],rfl⟩ route⟩

#print axioms mixed_fixed_complete
#print axioms packed_payloads_valid
#print axioms mixed_nominal_template_exact



/-- Choose the layout from the written patterns and the declaration. The
scrutinee can be any subexpression accepted by the same structural fold. -/
private def compileCaseTemplate (E : List EnumDecl) (arms : List (Pattern × Expr)) : Option CaseTemplate :=
  match familyInArms arms with
  | none => some plainCaseTemplate
  | some f => do
    let d ← E[f]?
    if nominalCover f d arms then some (mixedTemplate f d arms) else none

private theorem compiled_template_exact (E : List EnumDecl) (arms : List (Pattern × Expr))
    {h : CaseTemplate} (plan : compileCaseTemplate E arms = some h)
    (notEmpty : arms ≠ []) (route : AllRouted h.router arms) : TemplateExact E h arms := by
  cases found : familyInArms arms with
  | none =>
    have eq : plainCaseTemplate = h := Option.some.inj (by simpa [compileCaseTemplate,found] using plan)
    cases eq
    exact plain_template_exact E route notEmpty
  | some f =>
    have selected := familyInArms_some found
    cases dl : E[f]? with
    | none => simp [compileCaseTemplate,found,dl] at plan
    | some d =>
      have form : compileCaseTemplate E arms =
          (if nominalCover f d arms then some (mixedTemplate f d arms) else none) := by
        simp only [compileCaseTemplate,found]
        change (E[f]?).bind _ = _
        rw [dl,Option.bind_some]
      cases covered : nominalCover f d arms with
      | false => rw [form,covered] at plan; cases plan
      | true =>
        rw [form,covered] at plan
        have eq : mixedTemplate f d arms = h := Option.some.inj plan
        cases eq
        exact mixed_nominal_template_exact E f d arms dl selected covered route


mutual
  /-- The sole extended emitter: lookups already contain E/K packets.  Let
  recurses into each syntactic child once, even with many value reads; replaying
  a captured packet does not recurse into an expression outside the syntax. -/
  private def linked (env : Env) (frames : List PacketPair) (e : Expr) : Option PacketPair :=
    match e with
    | .var i => frames[i]?
    | .lit z => some (resultPair (linkLit z))
    | .ctor f k => do
      let decl ← env.enums[f]?
      let payload ← decl.constructors[k]?
      pure (resultPair (linkSig (decl.signature f payload)))
    | .lam body => do
      let r ← linked env (paramFrame :: frames.map (offsetPair 1 0)) body
      pure (resultPair (linkAbstract r.1))
    | .app fn arg => do
      let f ← linked env frames fn
      let a ← linked env frames arg
      pure (resultPair (linkApp f.1 (linkFill a.2)))
    | .field body key => do
      let r ← linked env frames body
      pure (linkField r.1 key,linkFieldPlan r.2 key)
    | .letE rhs body => do
      let r ← linked env frames rhs
      let b ← linked env (nextFrames rhs.isValue r frames) body
      pure (linkLetE rhs.isValue r.1 b.1,linkLetK rhs.isValue r.1 b.2)
    | .record fs => do
      let r ← linkedFields env frames fs
      pure (resultPair (linkRecord r))
    | .caseE source arms => do
      let h ← compileCaseTemplate env.enums arms
      let r ← linked env frames source
      let a ← linkedArms env h.router frames arms
      pure (resultPair (closeRouted r.1 a h))
  termination_by structural e

  private def linkedFields (env : Env) (frames : List PacketPair) (fs : List (Nat × Expr)) :
      Option LFields :=
    match fs with
    | [] => some linkEmpty
    | (key,e)::rest => do
      let head ← linked env frames e
      let tail ← linkedFields env frames rest
      pure (linkCons key head.1 tail)
  termination_by structural fs

  private def linkedArms (env : Env) (router : ArmRouter) (frames : List PacketPair)
      (arms : List (Pattern × Expr)) : Option LResult :=
    match arms with
    | [] => none
    | (pat,body)::tail => do
      let s ← router.route tail.length pat
      if s.start+s.width ≤ router.slots then
        let b ← linked env (payloadFrames s.width frames) body
        let head := routeArm s router.slots b.1
        match tail with
        | [] => pure head
        | _::_ => (linkedArms env router frames tail).map (armJoin head)
      else none
  termination_by structural arms
end

mutual
  private theorem linked_exact (env : Env) (frames : List PacketPair) (e : Expr)
      {Γ : World} (fit : FrameFits env.enums Γ frames)
      {p : PacketPair} (r : linked env frames e = some p) : DualExact env.enums Γ e p := by
    cases e with
    | var j => exact fit j p r
    | lit z =>
      cases Option.some.inj r
      have a := linkLit_exact env.enums Γ z
      exact ⟨a,linkProducer_exact a (fun _ _ => literal_recover _ _ _)⟩
    | ctor f k =>
      cases got : env.enums[f]? with
      | none => simp [linked,got] at r
      | some decl =>
        cases atTag : decl.constructors[k]? with
        | none => simp [linked,got,atTag] at r
        | some args =>
          have eq : resultPair (linkSig (decl.signature f args)) = p :=
            Option.some.inj (by simpa [linked,got,atTag] using r)
          cases eq
          have a := linkCtor_exact (Γ := Γ) f k decl args got atTag
          exact ⟨a,linkProducer_exact a (fun _ _ => constructor_recover _ _ _ _)⟩
    | lam body =>
      cases h : linked env (paramFrame::frames.map (offsetPair 1 0)) body with
      | none => simp [linked,h] at r
      | some b =>
        have eq : resultPair (linkAbstract b.1) = p := Option.some.inj (by simpa [linked,h] using r)
        cases eq
        have exactBody := linked_exact env _ body (frameLambda fit) h
        have a := linkAbstract_exact exactBody.1
        exact ⟨a,linkProducer_exact a (fun _ _ => lambda_recover _ _ _)⟩
    | app fn arg =>
      cases h : linked env frames fn with
      | none => simp [linked,h] at r
      | some f =>
        cases j : linked env frames arg with
        | none => simp [linked,h,j] at r
        | some a =>
          have eq : resultPair (linkApp f.1 (linkFill a.2)) = p :=
            Option.some.inj (by simpa [linked,h,j] using r)
          cases eq
          have left := linked_exact env frames fn fit h
          have right := linked_exact env frames arg fit j
          have got := linkApp_exact left.1 (linkFill_exact right.2)
          exact ⟨got,linkProducer_exact got (fun _ _ => application_recover _ _ _ _)⟩
    | field src key =>
      cases h : linked env frames src with
      | none => simp [linked,h] at r
      | some a =>
        have eq : (linkField a.1 key,linkFieldPlan a.2 key) = p :=
          Option.some.inj (by simpa [linked,h] using r)
        cases eq
        have q := linked_exact env frames src fit h
        exact ⟨linkField_exact key q.1,linkFieldPlan_exact key q.2⟩
    | letE rhs body =>
      cases h : linked env frames rhs with
      | none => simp [linked,h] at r
      | some a =>
        cases j : linked env (nextFrames rhs.isValue a frames) body with
        | none => simp [linked,h,j] at r
        | some b =>
          have eq : (linkLetE rhs.isValue a.1 b.1,linkLetK rhs.isValue a.1 b.2) = p :=
            Option.some.inj (by simpa [linked,h,j] using r)
          cases eq
          have left := linked_exact env frames rhs fit h
          have right := linked_exact env _ body (nextFrames_fits fit left) j
          exact ⟨linkLetE_exact left.1 right.1,linkLetK_exact left.1 right.2⟩
    | record fs =>
      cases h : linkedFields env frames fs with
      | none => simp [linked,h] at r
      | some a =>
        have eq : resultPair (linkRecord a) = p := Option.some.inj (by simpa [linked,h] using r)
        cases eq
        have q := linkedFields_exact env frames fs fit h
        have a := linkRecord_exact q
        exact ⟨a,linkProducer_exact a (fun _ _ => record_recover _ _ _)⟩
    | caseE src arms =>
      cases h : compileCaseTemplate env.enums arms with
      | none => simp [linked,h] at r
      | some template =>
        cases j : linked env frames src with
        | none => simp [linked,h,j] at r
        | some q =>
          cases k : linkedArms env template.router frames arms with
          | none => simp [linked,h,j,k] at r
          | some a =>
            have eq : resultPair (closeRouted q.1 a template) = p :=
              Option.some.inj (by simpa [linked,h,j,k] using r)
            cases eq
            have compiled := linked_exact env frames src fit j
            obtain ⟨vs,good,nonEmpty⟩ := linkedArms_exact env template.router frames arms fit k
            have checked := compiled_template_exact env.enums arms h nonEmpty good
            have valid := closeRouted_exact compiled.1 vs checked nonEmpty
            exact ⟨valid,linkProducer_exact valid (fun _ _ => case_recover _ _ _ _)⟩
  termination_by structural e

  private theorem linkedFields_exact (env : Env) (frames : List PacketPair) (fs : List (Nat × Expr))
      {Γ : World} (fit : FrameFits env.enums Γ frames)
      {r : LFields} (hit : linkedFields env frames fs = some r) :
      FExact env.enums Γ fs r := by
    cases fs with
    | nil =>
      cases Option.some.inj hit
      exact linkEmpty_exact _ _
    | cons tagged tail =>
      obtain ⟨k,head⟩ := tagged
      cases a : linked env frames head with
      | none => simp [linkedFields,a] at hit
      | some x =>
        cases b : linkedFields env frames tail with
        | none => simp [linkedFields,a,b] at hit
        | some y =>
          have eq : linkCons k x.1 y = r := Option.some.inj (by simpa [linkedFields,a,b] using hit)
          cases eq
          exact linkCons_exact k (linked_exact env frames head fit a).1
            (linkedFields_exact env frames tail fit b)
  termination_by structural fs

  private theorem linkedArms_exact (env : Env) (router : ArmRouter) (frames : List PacketPair)
      (arms : List (Pattern × Expr)) {Γ : World}
      (fit : FrameFits env.enums Γ frames) {r : LResult}
      (hit : linkedArms env router frames arms = some r) :
      FitsArmExact env.enums Γ router 0 arms r ∧ AllRouted router arms ∧ arms ≠ [] := by
    cases arms with
    | nil => simp [linkedArms] at hit
    | cons hd tail =>
      obtain ⟨pat,body⟩ := hd
      cases look : router.route tail.length pat with
      | none => simp [linkedArms,look] at hit
      | some s =>
        by_cases bound : s.start+s.width ≤ router.slots
        · cases b : linked env (payloadFrames s.width frames) body with
          | none => simp [linkedArms,look,bound,b] at hit
          | some q =>
            have bh := linked_exact env _ body (payloadFrames_fits fit s.width) b
            have head := fitSingle_arms look bound bh.1
            rw [linkedArms,look] at hit
            change (if s.start+s.width ≤ router.slots then
              (linked env (payloadFrames s.width frames) body).bind (fun w =>
                match tail with
                | [] => some (routeArm s router.slots w.1)
                | _::_ => (linkedArms env router frames tail).map
                    (armJoin (routeArm s router.slots w.1))) else none) = some r at hit
            rw [ite_eq_left bound,b,Option.bind_some] at hit
            cases tail with
            | nil =>
              have eq : routeArm s router.slots q.1 = r := Option.some.inj hit
              cases eq
              exact ⟨head,AllRouted.cons look bound trivial,by simp⟩
            | cons tailHead tailRest =>
              change (linkedArms env router frames (tailHead::tailRest)).map
                (armJoin (routeArm s router.slots q.1)) = some r at hit
              cases a : linkedArms env router frames (tailHead::tailRest) with
              | none => simp [a] at hit
              | some rest =>
                have eq : armJoin (routeArm s router.slots q.1) rest = r :=
                  Option.some.inj (by simpa [a] using hit)
                cases eq
                obtain ⟨g,route,_⟩ := linkedArms_exact env router frames (tailHead::tailRest) fit a
                exact ⟨fitJoin_arms head g,AllRouted.cons look bound route,by simp⟩
        · simp [linkedArms,look,bound] at hit
  termination_by structural arms
end

private def closedPacket (p : LResult) : Option Scheme :=
  match p.1.demands,p.2 with
  | [],[] => some p.1.packet
  | _,_ => none

/-- Structural emission including both kinds of let, before deciding whether
the finite scheme has an instance. A still-open frame cannot escape. -/
def emitLexical (env : Env) (e : Expr) : Option Scheme := do
  let p ← linked env (rootFrames env) e
  closedPacket p.1

theorem emitLexical_exact (env : Env) (e : Expr) (s : Scheme)
    (emits : emitLexical env e = some s) (t : MonoTy) :
    Typing env e t ↔ ∃ u, s.Instance u ∧ Subtype u t := by
  cases got : linked env (rootFrames env) e with
  | none => simp [emitLexical,got] at emits
  | some a =>
    have closed : closedPacket a.1 = some s := by simpa [emitLexical,got] using emits
    cases n : a.1.1.demands <;> cases z : a.1.2 <;> simp [closedPacket,n,z] at closed
    subst s
    have h := (linked_exact env _ e (rootFrames_fits env) got).1
    have iv : ValidWorld (rootWorld env) [] [] :=
      ⟨(fun _ h => (List.not_mem_nil h).elim),(fun _ h => (List.not_mem_nil h).elim),rfl,rfl⟩
    constructor
    · intro typed
      obtain ⟨x,c,rows,_,_,lower⟩ := h.2 [] [] t iv typed
      exact ⟨_,instance_write _ x c rows lower.1,lower⟩
    · rintro ⟨u,inst,below⟩
      obtain ⟨x,c,rows,valid,rfl⟩ := instance_read _ inst
      exact .subsume (h.1 [] [] x iv c rows valid (fun _ => by rw [n]; trivial)
        (by rw [z]; exact shares_nil _ _)) below

#print axioms emitLexical
#print axioms emitLexical_exact



private def ShareScope {n : Nat} (m : Nat) (xs : Shares n) : Prop :=
  ∀ a ∈ xs, a.1 < m

private abbrev EScope (d m : Nat) (a : LResult) :=
  NeedScope d a.1.demands ∧ ShareScope m a.2
private abbrev KScope (d m : Nat) (a : LPlan) :=
  PlanScope d a.1 ∧ ShareScope m a.2
private abbrev CScope (d m : Nat) (a : LChecked) :=
  NeedScope d a.1.needs ∧ ShareScope m a.2
private abbrev FScope (d m : Nat) (a : LFields) :=
  NeedScope d a.1.needs ∧ ShareScope m a.2
private abbrev PairScope (d m : Nat) (a : PacketPair) :=
  EScope d m a.1 ∧ KScope d m a.2
private abbrev FrameScope (d m : Nat) (xs : List PacketPair) :=
  ∀ a ∈ xs, PairScope d m a

private theorem shareScope_nil {n m : Nat} : ShareScope m ([] : Shares n) :=
  fun _ h => (List.not_mem_nil h).elim

private theorem shareScope_rename {n o m : Nat} {xs : Shares n} (f : Fin n → Fin o)
    (h : ShareScope m xs) : ShareScope m (renameShares f xs) := by
  intro x mem
  obtain ⟨y,b,rfl⟩ := List.mem_map.mp mem
  exact h y b

private theorem sharesScope_append {n m : Nat} {a b : Shares n} (A : ShareScope m a)
    (B : ShareScope m b) : ShareScope m (a++b) :=
  fun t here => (List.mem_append.mp here).elim (A t) (B t)

private theorem linkFill_bounds {d m : Nat} {r : LPlan} (h : KScope d m r) :
    CScope d m (linkFill r) := ⟨fillPlan_scope h.1,shareScope_rename _ h.2⟩

private theorem resultPair_bounds {d m : Nat} {r : LResult} (h : EScope d m r) :
    PairScope d m (resultPair r) := ⟨h,producerPlan_scope h.1,h.2⟩

private theorem linkApp_bounds {d m : Nat} {f : LResult} {a : LChecked}
    (h : EScope d m f) (k : CScope d m a) :
    EScope d m (linkApp f a) :=
  ⟨scope_mem_app (scope_rename d _ _ h.1) (scope_rename d _ _ k.1),
    sharesScope_append (shareScope_rename _ h.2) (shareScope_rename _ k.2)⟩

private theorem linkCons_bounds {d m : Nat} {f : LResult} {a : LFields}
    (key : Nat) (h : EScope d m f) (k : FScope d m a) :
    FScope d m (linkCons key f a) :=
  ⟨scope_mem_app (scope_rename d _ _ h.1) (scope_rename d _ _ k.1),
    sharesScope_append (shareScope_rename _ h.2) (shareScope_rename _ k.2)⟩

private theorem freshLinks_bounds {n o m : Nat} {z : Shares n} (f : Fin n → Fin o) (keep : Bool)
    (h : ShareScope (if keep then m else m+1) z) : ShareScope m (freshLinks keep f z) := by
  cases keep with
  | true => exact shareScope_rename f h
  | false =>
    intro x mem
    obtain ⟨⟨j,k⟩,hit,eq⟩ := List.mem_filterMap.mp mem
    have jh := h (j,k) hit
    by_cases z : j = 0
    · simp [z] at eq
    · simp only [z,ite_false] at eq
      cases Option.some.inj eq
      change j - 1 < m
      change j < m+1 at jh
      omega

private theorem shareRows_bounds {d m : Nat} {r : LResult} {b : OpenRows} (keep : Bool)
    (rOk : EScope d m r) (nOk : NeedScope d b.needs)
    (sOk : ShareScope (if keep then m else m+1) b.links) :
    NeedScope d (shareRows keep r b).needs ∧ ShareScope m (shareRows keep r b).links :=
  ⟨scope_mem_app (scope_rename d _ _ rOk.1) (scope_rename d _ _ nOk),
    sharesScope_append (shareScope_rename _ rOk.2) (freshLinks_bounds _ keep sOk)⟩

private theorem linkLet_bounds {d m : Nat} {r b : PacketPair} (keep : Bool)
    (a : EScope d m r.1) (bOk : PairScope d (if keep then m else m+1) b) :
    PairScope d m (linkLetE keep r.1 b.1,linkLetK keep r.1 b.2) := by
  have ev := shareRows_bounds (b := resultRows b.1) keep a bOk.1.1 bOk.1.2
  have kv := shareRows_bounds (b := planRows b.2) keep a bOk.2.1.1 bOk.2.2
  refine ⟨ev,⟨kv.1,?_⟩,kv.2⟩
  cases h : b.2.1.sink with
  | direct j => simpa only [linkLetK,raiseSink,h] using bOk.2.1.2
  | produced v => simp [linkLetK,raiseSink,h]

private theorem offsetNeeds_bounds {n d : Nat} {xs : Needs n} (h : NeedScope d xs) (k : Nat) :
    NeedScope (k+d) (offsetNeeds k xs) := by
  intro s mem
  obtain ⟨a,b,rfl⟩ := List.mem_map.mp mem
  exact Nat.add_lt_add_left (h a b) _

private theorem offsetShares_bounds {n m : Nat} {xs : Shares n} (h : ShareScope m xs) (k : Nat) :
    ShareScope (k+m) (offsetShares k xs) := by
  intro s mem
  obtain ⟨a,b,rfl⟩ := List.mem_map.mp mem
  exact Nat.add_lt_add_left (h a b) _

private theorem offsetPair_bounds {d m : Nat} {x : PacketPair}
    (h : PairScope d m x) (l k : Nat) : PairScope (l+d) (k+m) (offsetPair l k x) := by
  refine ⟨⟨offsetNeeds_bounds h.1.1 _,offsetShares_bounds h.1.2 _⟩,
    ⟨offsetNeeds_bounds h.2.1.1 _,?_⟩,offsetShares_bounds h.2.2 _⟩
  cases z : x.2.1.sink with
  | produced u => simp [offsetPair,offsetK,offsetSink,z]
  | direct j =>
    have b : j < d := by simpa only [z] using h.2.1.2
    simpa only [offsetPair,offsetK,offsetSink,z] using Nat.add_lt_add_left b l

private theorem scopeMap {d m : Nat} {xs : List PacketPair} (h : FrameScope d m xs)
    (l k : Nat) : FrameScope (l+d) (k+m) (xs.map (offsetPair l k)) := by
  intro r found
  obtain ⟨q,hq,rfl⟩ := List.mem_map.mp found
  exact offsetPair_bounds (h q hq) l k

private theorem scopeFrameLambda {d m : Nat} {xs : List PacketPair} (h : FrameScope d m xs) :
    FrameScope (d+1) m (paramFrame :: xs.map (offsetPair 1 0)) := by
  intro x got
  rcases List.mem_cons.mp got with rfl | more
  · have small : 0 < d+1 := Nat.zero_lt_succ _
    refine ⟨⟨?_,shareScope_nil⟩,⟨not_needed,small⟩,shareScope_nil⟩
    intro t found
    cases List.mem_singleton.mp found
    exact small
  · have work := scopeMap h 1 0 x more
    simpa only [Nat.add_comm 1 d,Nat.zero_add] using work

private theorem scopeFrameLet {d m : Nat} {xs : List PacketPair} {r : PacketPair}
    (keep : Bool) (h : FrameScope d m xs) (q : PairScope d m r) :
    FrameScope d (if keep then m else m+1) (nextFrames keep r xs) := by
  cases keep with
  | true =>
    intro x got
    change x ∈ offsetPair 0 0 r :: xs.map (offsetPair 0 0) at got
    rcases List.mem_cons.mp got with rfl | more
    · simpa only [Nat.zero_add,ite_true] using offsetPair_bounds q 0 0
    · simpa only [Nat.zero_add,ite_true] using scopeMap h 0 0 x more
  | false =>
    intro x got
    change x ∈ monoFrame :: xs.map (offsetPair 0 1) at got
    rcases List.mem_cons.mp got with rfl | more
    · apply resultPair_bounds
      refine ⟨not_needed,?_⟩
      intro t hit
      cases List.mem_singleton.mp hit
      exact Nat.zero_lt_succ _
    · have work := scopeMap h 0 1 x more
      simpa only [Nat.add_comm 1 m,Nat.zero_add,Bool.false_eq_true,ite_false] using work

private theorem frameLength (keep : Bool) (r : PacketPair) (xs : List PacketPair) :
    (nextFrames keep r xs).length = xs.length+1 := by cases keep <;> simp [nextFrames]

private theorem armJoin_scope {d m : Nat} {a b : LResult}
    (A : EScope d m a) (B : EScope d m b) : EScope d m (armJoin a b) :=
  ⟨scope_mem_app (scope_rename d _ _ A.1) (scope_rename d _ _ B.1),
    sharesScope_append (shareScope_rename _ A.2) (shareScope_rename _ B.2)⟩

private theorem payloadFrameLen (n : Nat) (frames : List PacketPair) :
    (payloadFrames n frames).length = frames.length+n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [payloadFrames,ih,Nat.add_assoc]

private theorem payloadFrameBound {d m : Nat} {frames : List PacketPair}
    (old : FrameScope d m frames) (n : Nat) :
    FrameScope d (m+n) (payloadFrames n frames) := by
  induction n with
  | zero => exact old
  | succ n ih =>
    have ign : PairScope d (m+n) (resultPair (linkLit .unit)) :=
      resultPair_bounds ⟨not_needed,shareScope_nil⟩
    exact scopeFrameLet (r := resultPair (linkLit .unit)) false ih ign

private theorem routeArm_scope {d m : Nat} {a : LResult} {s : ArmSlice} {limit : Nat}
    (inside : s.start+s.width ≤ limit) (h : EScope d (m+s.width) a) :
    EScope d (m+limit) (routeArm s limit a) := by
  refine ⟨h.1,?_⟩
  intro row seen
  obtain ⟨r,mem,rfl⟩ := List.mem_map.mp seen
  have small := h.2 r mem
  change globalSlot s limit r.1 < m+limit
  unfold globalSlot
  split <;> omega

private theorem outerArm_scope {n m : Nat} {types : List (Ty (Fin n) .producer)}
    {refs : Shares n} (h : ShareScope (m+types.length) refs) :
    ShareScope m (armOuterAliases types refs) := by
  intro r seen
  obtain ⟨⟨j,k⟩,mem,result⟩ := List.mem_filterMap.mp seen
  by_cases p : j < types.length
  · simp [p] at result
  · simp only [p,ite_false] at result
    cases Option.some.inj result
    have past := h (j,k) mem
    change j - types.length < m
    change j < m+types.length at past
    omega

private theorem closeRouted_scope {d m : Nat} {s a : LResult} {h : CaseTemplate}
    (f : EScope d m s) (b : EScope d (m+h.router.slots) a) :
    EScope d m (closeRouted s a h) := by
  refine ⟨scope_mem_app (scope_rename d _ _ f.1) (scope_rename d _ _ b.1),?_⟩
  apply sharesScope_append (shareScope_rename _ f.2)
  apply outerArm_scope
  change ShareScope (m+(h.slots.map (Application.rename (caseHeader s a h))).length)
    (renameShares (caseBody s a h) a.2)
  rw [List.length_map]
  exact shareScope_rename _ b.2


mutual
  /-- Resolved source for the current structural emitter, independent of
  emission and satisfiability. A case uses the declaration selected from
  its resolved patterns, with ordinary shared payload constraints.
  The depth here is lexical, not the lambda-obligation or alias counter. -/
  inductive LexicalSyntax (env : Env) : Nat → Expr → Prop where
    | var {d j} : j < d → LexicalSyntax env d (.var j)
    | lit {d} (z : Literal) : LexicalSyntax env d (.lit z)
    | ctor {d f k decl args} : env.enums[f]? = some decl → decl.constructors[k]? = some args →
        LexicalSyntax env d (.ctor f k)
    | lam {d e} : LexicalSyntax env (d+1) e → LexicalSyntax env d (.lam e)
    | app {d f a} : LexicalSyntax env d f → LexicalSyntax env d a → LexicalSyntax env d (.app f a)
    | field {d e k} : LexicalSyntax env d e → LexicalSyntax env d (.field e k)
    | letE {d r b} : LexicalSyntax env d r → LexicalSyntax env (d+1) b → LexicalSyntax env d (.letE r b)
    | record {d fs} : LexicalFieldsSyntax env d fs → LexicalSyntax env d (.record fs)
    | caseE {d src arms h} : compileCaseTemplate env.enums arms = some h →
        LexicalSyntax env d src → LexicalArmsSyntax env h.router d arms →
        LexicalSyntax env d (.caseE src arms)

  inductive LexicalFieldsSyntax (env : Env) : Nat → List (Nat × Expr) → Prop where
    | nil {d} : LexicalFieldsSyntax env d []
    | cons {d k e fs} : LexicalSyntax env d e → LexicalFieldsSyntax env d fs →
        LexicalFieldsSyntax env d ((k,e)::fs)

  inductive LexicalArmsSyntax (env : Env) : ArmRouter → Nat → List (Pattern × Expr) → Prop where
    | one {d router pat body s} : router.route 0 pat = some s → s.start+s.width ≤ router.slots →
        LexicalSyntax env (d+s.width) body →
        LexicalArmsSyntax env router d [(pat,body)]
    | more {d router pat body s arm tail} : router.route (arm::tail).length pat = some s → s.start+s.width ≤ router.slots →
        LexicalSyntax env (d+s.width) body → LexicalArmsSyntax env router d (arm::tail) →
        LexicalArmsSyntax env router d ((pat,body)::arm::tail)
end

private theorem linked_covers {env : Env} {n : Nat} {e : Expr}
    (a : LexicalSyntax env n e) :
    ∀ (d m : Nat) (frames : List PacketPair), frames.length = n → FrameScope d m frames →
      ∃ p, linked env frames e = some p ∧ PairScope d m p := by
  induction a using LexicalSyntax.rec
    (motive_2 := fun n fs _ => ∀ d m (frames : List PacketPair), frames.length = n →
      FrameScope d m frames → ∃ q, linkedFields env frames fs = some q ∧ FScope d m q)
    (motive_3 := fun router n arms _ => ∀ d m (frames : List PacketPair), frames.length = n →
      FrameScope d m frames → ∃ q, linkedArms env router frames arms = some q ∧ EScope d (m+router.slots) q)
  case var n j lt =>
    intro d m frames len sc
    have q : j < frames.length := len.symm ▸ lt
    exact ⟨frames[j]'q,List.getElem?_eq_getElem q,sc _ (List.getElem_mem q)⟩
  case lit n z =>
    intro d m frames len scope
    exact ⟨_,rfl,resultPair_bounds ⟨not_needed,shareScope_nil⟩⟩
  case ctor n f k decl args h g =>
    intro d m frames len scope
    exact ⟨resultPair (linkSig (decl.signature f args)),by simp [linked,h,g],resultPair_bounds ⟨not_needed,shareScope_nil⟩⟩
  case lam n e _ ih =>
    intro d m frames len scope
    obtain ⟨p,h,w⟩ := ih (d+1) m (paramFrame :: frames.map (offsetPair 1 0))
      (by rw [List.length_cons,List.length_map,len]) (scopeFrameLambda scope)
    exact ⟨resultPair (linkAbstract p.1),by simp [linked,h],resultPair_bounds ⟨scope_outside d _ w.1.1,w.1.2⟩⟩
  case app n f a _ _ ihf iha =>
    intro d m frames len scope
    obtain ⟨p,h,w⟩ := ihf d m frames len scope
    obtain ⟨q,j,z⟩ := iha d m frames len scope
    exact ⟨_,by simp [linked,h,j],resultPair_bounds (linkApp_bounds w.1 (linkFill_bounds z.2))⟩
  case field n e k _ ih =>
    intro d m frames len scope
    obtain ⟨p,h,w⟩ := ih d m frames len scope
    exact ⟨(linkField p.1 k,linkFieldPlan p.2 k),by simp [linked,h],⟨scope_rename _ _ _ w.1.1,shareScope_rename _ w.1.2⟩,
      scopePlanField k w.2.1,w.2.2⟩
  case letE n r b _ _ ihr ihb =>
    intro d m frames len scope
    obtain ⟨p,h,w⟩ := ihr d m frames len scope
    obtain ⟨q,j,z⟩ := ihb d _ (nextFrames r.isValue p frames)
      ((frameLength _ _ _).trans (congrArg (·+1) len)) (scopeFrameLet r.isValue scope w)
    exact ⟨_,by simp [linked,h,j],linkLet_bounds r.isValue w.1 z⟩
  case record n fs _ ih =>
    intro d m frames len scope
    obtain ⟨p,h,w⟩ := ih d m frames len scope
    exact ⟨resultPair (linkRecord p),by simp [linked,h],resultPair_bounds w⟩
  case caseE n src arms template plan _ _ ihs iha =>
    intro d m frames len scope
    obtain ⟨p,h,w⟩ := ihs d m frames len scope
    obtain ⟨q,j,z⟩ := iha d m frames len scope
    exact ⟨resultPair (closeRouted p.1 q template),by simp [linked,plan,h,j],
      resultPair_bounds (closeRouted_scope w.1 z)⟩
  case nil =>
    exact ⟨linkEmpty,rfl,not_needed,shareScope_nil⟩
  case cons =>
    rename_i depth key child tail fp gp ihf iha d m frames len scope
    obtain ⟨p,h,w⟩ := ihf d m frames len scope
    obtain ⟨q,j,z⟩ := iha d m frames len scope
    exact ⟨linkCons key p.1 q,by simp [linkedFields,h,j],linkCons_bounds key w.1 z⟩
  case one =>
    rename_i n router pat body slice mode inside _ ih d m frames len scope
    obtain ⟨p,h,w⟩ := ih d (m+slice.width) (payloadFrames slice.width frames)
      (by rw [payloadFrameLen,len]) (payloadFrameBound scope slice.width)
    refine ⟨routeArm slice router.slots p.1,?_,routeArm_scope inside w.1⟩
    rw [linkedArms,List.length_nil,mode]
    change (if slice.start+slice.width ≤ router.slots then
      (linked env (payloadFrames slice.width frames) body).bind
        (fun b => some (routeArm slice router.slots b.1)) else none) = _
    rw [ite_eq_left inside,h]
    rfl
  case more =>
    rename_i n router pat body slice arm tail mode inside _ _ ih other d m frames len scope
    obtain ⟨p,h,w⟩ := ih d (m+slice.width) (payloadFrames slice.width frames)
      (by rw [payloadFrameLen,len]) (payloadFrameBound scope slice.width)
    obtain ⟨q,j,z⟩ := other d m frames len scope
    refine ⟨armJoin (routeArm slice router.slots p.1) q,?_,armJoin_scope (routeArm_scope inside w.1) z⟩
    rw [linkedArms,mode]
    change (if slice.start+slice.width ≤ router.slots then
      (linked env (payloadFrames slice.width frames) body).bind
        (fun b => (linkedArms env router frames (arm::tail)).map (armJoin (routeArm slice router.slots b.1)))
      else none) = _
    rw [ite_eq_left inside,h,j]
    rfl

theorem emitLexical_covers {env : Env} {e : Expr} (f : LexicalSyntax env env.locals.length e) :
    ∃ s, emitLexical env e = some s := by
  have root : FrameScope 0 0 (rootFrames env) := by
    intro q found
    obtain ⟨a,_,rfl⟩ := List.mem_map.mp found
    exact resultPair_bounds ⟨not_needed,shareScope_nil⟩
  obtain ⟨p,hit,safe⟩ := linked_covers f 0 0 (rootFrames env) (List.length_map ..) root
  have n : p.1.1.demands = [] := by
    cases h : p.1.1.demands with
    | nil => rfl
    | cons a _ =>
      have got := safe.1.1 a (by rw [h]; exact .head _)
      exact (Nat.not_lt_zero _ got).elim
  have m : p.1.2 = [] := by
    cases h : p.1.2 with
    | nil => rfl
    | cons a _ =>
      have got := safe.1.2 a (by rw [h]; exact .head _)
      exact (Nat.not_lt_zero _ got).elim
  exact ⟨p.1.1.packet,by simp [emitLexical,hit,closedPacket,n,m]⟩

#print axioms emitLexical_covers


private def deadLetBody : Expr := .app (.lit (.int 0)) (.lit (.bool true))
private def deadValueLet : Expr := .letE (.lam deadLetBody) (.lit .unit)

private theorem deadBody_untypable {E : List EnumDecl} {Γ : List Binding} (t : MonoTy) :
    ¬ LocalTyping E Γ deadLetBody t := by
  intro typed
  obtain ⟨d,r,fn,_,_⟩ := invert_application typed (.lit (.int 0)) (.lit (.bool true)) rfl
  have contra := litScoped_below (.int 0) fn rfl
  have yes : Accepts CastTable.empty (.arrow d r) (.arrow .never .any) :=
    ⟨contra.2.1,⟨trivial,trivial⟩,Ground.arrow_backward d r .never .any
      (Ground.type_never CastTable.empty d) (fun c => Ground.type_any c r) CastTable.empty⟩
  have no : Ground.accepts (.int : MonoTy) (.arrow .never .any) = false := by decide
  have bad := (Ground.accepts_iff _ _).mpr (contra.2.2 CastTable.empty _ yes)
  change Ground.accepts (.int : MonoTy) (.arrow .never .any) = true at bad
  rw [no] at bad
  contradiction

/-- The emitter can still emit this resolved term, but cannot turn the
unused, ill-typed value RHS into an inhabited scheme. -/
theorem unused_value_gate_is_real (env : Env) (s : Scheme)
    (emits : emitLexical env deadValueLet = some s) : ¬ ∃ u, s.Instance u := by
  rintro ⟨u,inst⟩
  have proof := (emitLexical_exact env deadValueLet s emits u).mpr ⟨u,inst,subRefl u inst.1⟩
  have gate := ((value_let_iff (E := env.enums) (Γ := env.locals.map Binding.signature)
    (r := .lam deadLetBody) (b := .lit .unit) (t := u) rfl).mp proof).1
  obtain ⟨t,body⟩ := gate
  obtain ⟨d,r,vd,h,weak⟩ := LambdaReads.lambda_base body deadLetBody rfl
  exact deadBody_untypable r h

#print axioms declaration_openings_agree
#print axioms unused_value_gate_is_real

private def onlyBoolToInt : CastTable :=
  fun source target => source = .bool ∧ target = .int

private abbrev twoHeads : MonoTy := .union .int .bool

/-- Empty-table producer weakening already loses information without any
intervals. The empty table cannot distinguish Int-union-Bool from Any
through demand checks, but a permitted cast can. The all-table comparison
must be retained by a total solver. -/
theorem empty_table_does_not_decide_producer_subtyping :
    (∀ d, Accepts CastTable.empty twoHeads d ↔ Accepts CastTable.empty .any d) ∧
    ¬ Subtype .any twoHeads := by
  have joint_is_trivial : ∀ n probe,
      Probe.holdsAt CastTable.empty n twoHeads probe ↔
        Probe.holdsAt CastTable.empty n (.any : MonoTy) probe := by
    intro n probe
    cases n <;> cases probe <;>
      simp [Probe.holdsAt,Probe.step,CastTable.empty]
  constructor
  · intro d
    constructor
    · intro h
      exact ⟨trivial,h.2.1,fun n q z => (joint_is_trivial n q).mp (h.2.2 n q z)⟩
    · intro h
      exact ⟨⟨trivial,trivial⟩,h.2.1,fun n q z => (joint_is_trivial n q).mpr (h.2.2 n q z)⟩
  · intro sub
    have acceptsInt : Accepts onlyBoolToInt twoHeads .int := by
      refine ⟨⟨trivial,trivial⟩,trivial,?_⟩
      intro n probe
      cases n <;> cases probe <;>
        simp [Probe.holdsAt,Probe.step,CastTable.empty,onlyBoolToInt]
    have impossible := (sub.2.2 onlyBoolToInt .int acceptsInt).2.2 0 .int
    simp [Probe.holdsAt,Probe.step,CastTable.empty] at impossible

#print axioms empty_table_does_not_decide_producer_subtyping



private def HasEmptyProbe (d : Demand) : Prop :=
  ∃ q : Probe, q ≠ .trivial ∧ Probe.holdsAt CastTable.empty 0 d q

private def HeadThroughCast (c : CastTable) {p : Polarity} (t : Ty Empty p) : Prop :=
  match p,t with
  | .producer,_ => True
  | .demand,t => Probe.holdsAt c 0 t .int → HasEmptyProbe t

private theorem demand_head_requires_an_empty_observation (c : CastTable)
    {p : Polarity} (t : Ty Empty p) : HeadThroughCast c t := by
  induction t using Ty.rec (motive_2 := fun _ _ => True) (motive_3 := fun _ _ => True)
  case param k => cases k
  case int =>
    rename_i q
    cases q
    · exact True.intro
    · intro _
      refine ⟨.int,⟨?_,?_⟩⟩
      · intro h; cases h
      · simp [Probe.holdsAt,Probe.step]
  case bool =>
    rename_i q
    cases q
    · exact True.intro
    · intro _
      refine ⟨.bool,⟨?_,?_⟩⟩
      · intro h; cases h
      · simp [Probe.holdsAt,Probe.step]
  case unit =>
    rename_i q
    cases q
    · exact True.intro
    · intro _
      refine ⟨.unit,⟨?_,?_⟩⟩
      · intro h; cases h
      · simp [Probe.holdsAt,Probe.step]
  case never =>
    rename_i q
    cases q
    · exact True.intro
    · intro _
      refine ⟨.int,⟨?_,trivial⟩⟩
      intro h
      cases h
  case any =>
    rename_i q
    cases q
    · exact True.intro
    · intro impossible
      cases impossible
  case arrow =>
    rename_i q d r di ri
    cases q
    · exact True.intro
    · intro impossible
      cases impossible
  case union => exact True.intro
  case inter a b ia ib =>
    intro got
    rcases Centers.inter_observes.mp got with l | r
    · obtain ⟨q,ne,yes⟩ := ia l
      exact ⟨q,ne,Centers.inter_observes.mpr (.inl yes)⟩
    · obtain ⟨q,ne,yes⟩ := ib r
      exact ⟨q,ne,Centers.inter_observes.mpr (.inr yes)⟩
  case record =>
    rename_i q fs ih
    cases q
    · exact True.intro
    · intro impossible
      cases impossible
  case tycon =>
    rename_i q f as ih
    cases q
    · exact True.intro
    · intro seen
      cases as
      · refine ⟨.nominal f,⟨?_,?_⟩⟩
        · intro h; cases h
        · simp [Probe.holdsAt,Probe.step]
      all_goals cases seen
  all_goals exact True.intro

/-- The two valid hidden demands Int and Bool for one covariant producer
Int-union-Bool do not even have a common weakening that still guarantees
that producer in all cast tables. In particular, one common hidden demand
with branch-specific stronger intersections cannot model every opening. -/
theorem no_common_hidden_demand_for_two_heads :
    ¬ ∃ d : Demand,
      (∀ c, Guarantees c d twoHeads) ∧
      (∀ c, Guarantees c (.int : Demand) d) ∧
      (∀ c, Guarantees c (.bool : Demand) d) := by
  rintro ⟨d,back,l,r⟩
  have seen : Probe.holdsAt onlyBoolToInt 0 twoHeads .int := by
    simp [Probe.holdsAt,Probe.step,onlyBoolToInt]
  obtain ⟨q,ne,need⟩ := demand_head_requires_an_empty_observation onlyBoolToInt d (back _ _ _ seen)
  have lh := l CastTable.empty 0 q need
  have rh := r CastTable.empty 0 q need
  cases q <;> try contradiction
  all_goals simp [Probe.holdsAt,Probe.step,CastTable.empty] at lh rh

#print axioms no_common_hidden_demand_for_two_heads



/-- A lexical derivation for each arm, before choosing a payload-table route. -/
private inductive WrittenArmScopes (env : Env) (ctx : List Binding) (input : MonoTy) :
    List (Pattern × Expr) → Prop where
  | nil : WrittenArmScopes env ctx input []
  | cons {p body rest locals} :
      PayloadBinds env.enums input p locals →
      LexicalSyntax env (ctx.length+locals.length) body →
      WrittenArmScopes env ctx input rest →
      WrittenArmScopes env ctx input ((p,body)::rest)

private def CorrectRoutes (E : List EnumDecl) (input : MonoTy)
    (full : List (Pattern × Expr)) (r : ArmRouter) : Prop :=
  ∀ pre rest p body locals, full = pre++(p,body)::rest → PayloadBinds E input p locals →
    ∃ s, r.route rest.length p = some s ∧ s.start+s.width ≤ r.slots ∧ s.width = locals.length

private theorem scopedArms_routed {env : Env} {ctx : List Binding} {inp : MonoTy}
    {full as : List (Pattern × Expr)} {r : ArmRouter}
    (good : CorrectRoutes env.enums inp full r)
    (written : WrittenArmScopes env ctx inp as)
    (q : ∃ pre, full = pre++as) (nonEmpty : as ≠ []) :
    LexicalArmsSyntax env r ctx.length as := by
  induction written with
  | nil => exact (nonEmpty rfl).elim
  | @cons p body tail locals binds sc tailOK ih =>
    obtain ⟨pre,eq⟩ := q
    obtain ⟨s,read,within,sz⟩ := good pre tail p body locals eq binds
    have hs : LexicalSyntax env (ctx.length+s.width) body := by rwa [sz]
    cases tail with
    | nil =>
      exact .one read within hs
    | cons first tail =>
      exact .more read within hs
        (ih ⟨pre++[(p,body)],by rw [List.append_assoc]; exact eq⟩ (by simp))

private theorem familyInArms_none {as : List (Pattern × Expr)}
    (none : familyInArms as = .none) :
    ∀ f k n e, (Pattern.ctor f k n,e) ∉ as := by
  intro f k n e mem
  induction as with
  | nil => cases mem
  | cons a tail ih =>
    obtain ⟨p,b⟩ := a
    cases p with
    | wildcard | bind =>
      rcases List.mem_cons.mp mem with bad | rest
      · have no := congrArg Prod.fst bad
        contradiction
      · exact ih none rest
    | ctor g tag arity => cases none

private theorem plain_correct_routes (E : List EnumDecl) (inp : MonoTy)
    {as : List (Pattern × Expr)} (noCtor : familyInArms as = none) :
    CorrectRoutes E inp as plainCaseTemplate.router := by
  intro pre rest p body locals eq bind
  cases p with
  | wildcard =>
    have e : locals = [] := bind
    subst locals
    exact ⟨⟨0,0⟩,rfl,by decide,rfl⟩
  | bind =>
    have e : locals = [inp] := bind
    subst locals
    exact ⟨⟨0,1⟩,rfl,by decide,rfl⟩
  | ctor f k n =>
    exact (familyInArms_none noCtor f k n body (eq.symm ▸ List.mem_append_right _ (.head _))).elim

private theorem reverse_cover (E : List EnumDecl) (f : Nat) (d : EnumDecl)
    (x : Assignment d.modes.length) (as : List (Pattern × Expr))
    (lookup : E[f]? = some d) (good : CaseCovered E (plainInput d f x) as) :
    nominalCover f d as = true := by
  unfold nominalCover
  apply Bool.or_eq_true_iff.mpr
  rcases good with defaultArm | ⟨g,found,spine,eq,reg,m,tags⟩
  · exact .inl (List.any_eq_true.mpr defaultArm)
  · unfold plainInput at eq
    rw [result_exposure_spine] at eq
    cases eq
    have same : found = d := Option.some.inj (reg.symm.trans lookup)
    subst found
    exact .inr (List.all_eq_true.mpr (fun j hit => List.any_eq_true.mpr (tags j (List.mem_range.mp hit))))

private theorem mixed_correct_routes {E : List EnumDecl} {inp : MonoTy}
    (f : Nat) (d : EnumDecl) (full : List (Pattern × Expr))
    (lookup : E[f]? = some d) (ref : Assignment d.modes.length)
    (opening : inp.Exposes (plainInput d f ref)) :
    CorrectRoutes E inp full (mixedTemplate f d full).router := by
  intro pre rest p body locals eq binds
  cases p with
  | wildcard =>
    have e : locals = [] := binds
    subst locals
    exact ⟨⟨0,0⟩,rfl,Nat.zero_le _,rfl⟩
  | bind =>
    have e : locals = [inp] := binds
    subst locals
    refine ⟨⟨0,1⟩,rfl,?_,rfl⟩
    change 0+1 ≤ ((mixedSlots f d full)).length
    simp only [mixedSlots,List.length_cons,Nat.zero_add]
    omega
  | ctor g tag arity =>
    obtain ⟨decl,dl,args,tagAt,n,y,cy,exposed,ls,good⟩ := binds
    have eqFamily := exposed_family_unique d decl f g ref y opening exposed
    subst g
    have sameDecl := Option.some.inj (dl.symm.trans lookup)
    subst decl
    have ready : declArmArgs f d (.ctor f tag arity) = some args := by
      simp [declArmArgs,tagAt,n]
    have address : full.reverse[rest.length]? = some (.ctor f tag arity,body) := by
      rw [eq]
      exact reverse_head_at pre rest _
    obtain ⟨hlt,read⟩ := mixed_group_at address ready
    have bound := payloadOffset_inside read
    have len : (args.map fun a => (a.toTy .producer).subst
        (spliceViews d.modes.get (baseBlock full.length d.modes.length)
          (enumBlock (⟨rest.length,hlt⟩ : Fin full.length).castSucc) (blockPool full.length d.modes.length))).length =
      args.length := List.length_map ..
    rw [len] at bound
    have route : (mixedTemplate f d full).router.route rest.length (.ctor f tag arity) =
        some ⟨1+payloadOffset (mixedGroups f d full) rest.length,args.length⟩ := by
      change (declArmArgs f d (.ctor f tag arity)).map _ = _
      rw [ready]
      rfl
    refine ⟨_,route,?_,?_⟩
    · change _ ≤ (mixedSlots f d full).length
      simp only [mixedSlots,List.length_cons]
      omega
    · rw [ls,List.length_map]

private theorem case_plan_of_typing {E : List EnumDecl} {ctx : List Binding}
    {inp out : MonoTy} {as : List (Pattern × Expr)}
    (covered : CaseCovered E inp as) (h : ArmsTyping E ctx inp as out) :
    ∃ plan, compileCaseTemplate E as = some plan ∧ CorrectRoutes E inp as plan.router := by
  cases f : familyInArms as with
  | none => exact ⟨plainCaseTemplate,by simp [compileCaseTemplate,f],plain_correct_routes E inp f⟩
  | some family =>
    obtain ⟨tag,n,body,seen⟩ := familyInArms_some f
    obtain ⟨ls,bind⟩ := memberPayload h _ _ seen
    obtain ⟨d,lookup,args,atTag,len,x,c,opened,rest⟩ := bind
    have v := reverse_cover E family d x as lookup (normalize_case_coverage E d family x inp c opened as covered)
    refine ⟨mixedTemplate family d as,?_,mixed_correct_routes family d as lookup x opened⟩
    simp only [compileCaseTemplate,f]
    change (E[family]?).bind _ = _
    rw [lookup,Option.bind_some]
    simp only [v,ite_true]

private theorem typing_lexical {env : Env} {ctx : List Binding}
    {e : Expr} {p : Polarity} {t : Ty Empty p} (h : LocalTyping env.enums ctx e t) :
    LexicalSyntax env ctx.length e := by
  induction h using LocalTyping.rec
    (motive_2 := fun _ {_} _ _ => True)
    (motive_3 := fun ctx fs _ _ => LexicalFieldsSyntax env ctx.length fs)
    (motive_4 := fun ctx inp as _ _ => WrittenArmScopes env ctx inp as)
  case var =>
    rename_i found _ _
    obtain ⟨lt,_⟩ := List.getElem?_eq_some_iff.mp found
    exact .var lt
  case lit => exact .lit _
  case lam =>
    rename_i ih
    exact .lam ih
  case app =>
    rename_i l r
    exact .app l r
  case letValue =>
    rename_i l r
    exact .letE l r
  case letMono =>
    rename_i l r
    exact .letE l r
  case record =>
    rename_i ih
    exact .record ih
  case field =>
    rename_i ih
    exact .field ih
  case ctor =>
    rename_i atDecl atTag _
    exact .ctor atDecl atTag
  case caseE =>
    rename_i _ ne cover tv src bodies
    obtain ⟨plan,selected,route⟩ := case_plan_of_typing cover tv
    exact .caseE selected src (scopedArms_routed route bodies ⟨[],rfl⟩ ne)
  case subsume =>
    rename_i ih
    exact ih
  case check =>
    rename_i ih
    exact ih
  case mono => trivial
  case parameter => trivial
  case signature => trivial
  case poly => trivial
  case nil => exact .nil
  case cons =>
    rename_i ih it
    exact .cons ih it
  case nil => exact .nil
  case cons =>
    rename_i pat loc _ _ _ binds _ _
    intro head rest
    refine WrittenArmScopes.cons (locals := loc) ?_ ?_ rest
    · cases pat <;> exact binds
    · simpa only [List.length_append,List.length_map,Nat.add_comm] using head

/-- Emission is total on the declarative pure syntax: a typed expression
always gets an ordinary finite packet, and that packet denotes exactly its
types up to subsumption. This says nothing about a decision procedure for
inhabiting the packet or the old public inference entry. -/
theorem emitLexical_total_on_typing {env : Env} {e : Expr} {t : MonoTy} (h : Typing env e t) :
    ∃ s, emitLexical env e = some s ∧ ∀ t', Typing env e t' ↔ ∃ u, s.Instance u ∧ Subtype u t' := by
  have ready := typing_lexical h
  rw [List.length_map] at ready
  obtain ⟨s,out⟩ := emitLexical_covers ready
  exact ⟨s,out,emitLexical_exact env e s out⟩

#print axioms emitLexical_total_on_typing

/-- The remaining solver target is exactly ordinary packet satisfiability,
not recovery of a lost case witness or an exception path in the emitter. -/
theorem emitLexical_inhabited_iff_typable (env : Env) (e : Expr) :
    (∃ s t, emitLexical env e = some s ∧ s.Instance t) ↔ ∃ t : MonoTy, Typing env e t := by
  constructor
  · rintro ⟨s,t,emits,inst⟩
    exact ⟨t,(emitLexical_exact env e s emits t).mpr ⟨t,inst,subRefl t inst.1⟩⟩
  · rintro ⟨t,typed⟩
    obtain ⟨s,emits,spec⟩ := emitLexical_total_on_typing typed
    obtain ⟨u,inst,_⟩ := (spec t).mp typed
    exact ⟨s,u,emits,inst⟩

theorem emitLexical_none_untypable {env : Env} {e : Expr} (no : emitLexical env e = none) :
    ¬ ∃ t : MonoTy, Typing env e t := by
  intro typed
  obtain ⟨s,t,emitted,inst⟩ := (emitLexical_inhabited_iff_typable env e).mpr typed
  rw [no] at emitted
  contradiction

#print axioms emitLexical_inhabited_iff_typable
#print axioms emitLexical_none_untypable


private theorem primitive_unknown_of_subtype (s : Scheme) {a b : Ty (Fin s.parameters) .producer}
    (row : Bound.subtype a b ∈ s.bounds) :
    primitiveDecisionUnknown s = some .explicitRow ∧ primitiveSchemeDecision s = none := by
  have miss : PrimitiveCase.listRows s.bounds = none := by
    cases h : PrimitiveCase.listRows s.bounds with
    | none => rfl
    | some bs => exact False.elim (PrimitiveCase.listRows_supported _ h _ row)
  have kind : primitiveDecisionUnknown s = some .explicitRow := by
    unfold primitiveDecisionUnknown
    rw [miss]
  exact ⟨kind,(primitiveDecisionUnknown_exact s).mpr (by rw [kind]; rfl)⟩

/-- Every emitted top-level case really contains the all-table producer
comparison. A failure in the old row phase is not a certificate that
the declarative case has no type. -/
theorem emitLexical_case_legacy_unknown (env : Env) (e : Expr) (arms : List (Pattern × Expr))
    (s : Scheme) (emits : emitLexical env (.caseE e arms) = some s) :
    primitiveDecisionUnknown s = some .explicitRow ∧ primitiveSchemeDecision s = none := by
  cases h : compileCaseTemplate env.enums arms with
  | none => simp [emitLexical,linked,h] at emits
  | some plan =>
    cases a : linked env (rootFrames env) e with
    | none => simp [emitLexical,linked,h,a] at emits
    | some src =>
      cases b : linkedArms env plan.router (rootFrames env) arms with
      | none => simp [emitLexical,linked,h,a,b] at emits
      | some ps =>
        let pair := closeRouted src.1 ps plan
        have got : closedPacket pair = some s := by
          simpa [emitLexical,linked,h,a,b,pair] using emits
        cases n : pair.1.demands <;> cases sh : pair.2 <;> simp [closedPacket,n,sh] at got
        subst s
        exact primitive_unknown_of_subtype _ (.head _)

#print axioms emitLexical_case_legacy_unknown


namespace AppliedResiduation

/-- For each declared position, the least demanding slot test, with no
requirement on the visible payload. This does not change the position
or the applied family. -/
def quiet : TyArgs Empty .producer → TyArgs Empty .demand
  | .nil => .nil
  | .cov _ r => .cov .any (quiet r)
  | .contra _ r => .contra .never (quiet r)
  | .inv _ _ r => .inv .never .any (quiet r)
  | .unused r => .unused (quiet r)

private theorem empty_any_mono (c : CastTable) (a : MonoTy) (n : Nat) (q : Probe)
    (h : Probe.holdsAt CastTable.empty n (.any : Demand) q) :
    Probe.holdsAt c n a q := by
  have h' : Probe.holdsAt c n (.any : Demand) q := by cases n <;> cases q <;> exact h
  exact Ground.type_any c a n q h'

private theorem never_probe {p : Polarity} (c : CastTable) (n : Nat) (q : Probe) :
    Probe.holdsAt c n (.never : Ty Empty p) q := by
  cases n <;> cases q <;> trivial

private def QuietLaws {p : Polarity} (a : TyArgs Empty p) : Prop :=
  match p,a with
  | .producer,a => (quiet a).modes = a.modes ∧ (quiet a).Valid ∧
      ∀ c, Applied.SlotTests c a (quiet a)
  | .demand,_ => True

private theorem quiet_laws {p : Polarity} (a : TyArgs Empty p) : QuietLaws a := by
  refine TyArgs.rec (motive_1 := fun _ _ => True) (motive_2 := fun _ a => QuietLaws a)
    (motive_3 := fun _ _ => True) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ a
  case refine_12 =>
    intro pol
    cases pol
    · simp only [QuietLaws,quiet,TyArgs.modes,TyArgs.Valid]
      exact ⟨trivial,trivial,Applied.nil_holds⟩
    · trivial
  case refine_13 =>
    intro pol arg tail he ih
    cases pol
    · simp only [QuietLaws,quiet,TyArgs.modes,TyArgs.Valid]
      change (quiet tail).modes = tail.modes ∧ (quiet tail).Valid ∧
        (∀ c, Applied.SlotTests c tail (quiet tail)) at ih
      obtain ⟨m,v,h⟩ := ih
      exact ⟨congrArg (fun xs : List Variance => Variance.covariant :: xs) m,⟨trivial,v⟩,fun c =>
        (Applied.cov_iff c arg .any tail (quiet tail)).mpr ⟨empty_any_mono c arg,h c⟩⟩
    · trivial
  case refine_14 =>
    intro pol arg tail he ih
    cases pol
    · simp only [QuietLaws,quiet,TyArgs.modes,TyArgs.Valid]
      change (quiet tail).modes = tail.modes ∧ (quiet tail).Valid ∧
        (∀ c, Applied.SlotTests c tail (quiet tail)) at ih
      obtain ⟨m,v,h⟩ := ih
      refine ⟨congrArg (fun xs : List Variance => Variance.contravariant :: xs) m,⟨trivial,v⟩,
        fun c => (Applied.contra_iff c arg .never tail (quiet tail)).mpr ⟨?_,h c⟩⟩
      intro n u f q _
      exact Casts.observes_mono CastTable.empty c (fun _ _ no => False.elim no) n u q
        (f q (never_probe _ _ _))
    · trivial
  case refine_15 =>
    intro pol l u tail he hf ih
    cases pol
    · simp only [QuietLaws,quiet,TyArgs.modes,TyArgs.Valid]
      change (quiet tail).modes = tail.modes ∧ (quiet tail).Valid ∧
        (∀ c, Applied.SlotTests c tail (quiet tail)) at ih
      obtain ⟨m,v,h⟩ := ih
      exact ⟨congrArg (fun xs : List Variance => Variance.invariant :: xs) m,⟨trivial,trivial,fun c => Ground.type_any c .never,v⟩,fun c =>
        (Applied.inv_iff c l .never u .any tail (quiet tail)).mpr
          ⟨fun t => Ground.type_any t l,fun t => Ground.type_never t u,h c⟩⟩
    · trivial
  case refine_16 =>
    intro pol tail ih
    cases pol
    · simp only [QuietLaws,quiet,TyArgs.modes,TyArgs.Valid]
      change (quiet tail).modes = tail.modes ∧ (quiet tail).Valid ∧
        (∀ c, Applied.SlotTests c tail (quiet tail)) at ih
      obtain ⟨m,v,h⟩ := ih
      exact ⟨congrArg (fun xs : List Variance => Variance.unused :: xs) m,v,fun c =>
        (Applied.unused_iff c tail (quiet tail)).mpr (h c)⟩
    · trivial
  all_goals intros; trivial

private theorem quiet_accepts {f : Nat} {a : TyArgs Empty .producer}
    (ok : a.Valid) (arity : a.modes ≠ []) (c : CastTable) :
    Accepts c (.tycon f a) (.tycon f (quiet a)) := by
  have h := quiet_laws a
  have modes : (quiet a).modes = a.modes := h.1
  exact (Applied.accepts_iff c f f a (quiet a) (fun e => arity (modes.symm.trans e))).mpr
    ⟨ok,h.2.1,rfl,modes.symm,h.2.2 c⟩

private def ShapeProbe : Probe → Prop
  | .trivial | .applied .. | .slot .. => True
  | _ => False

private theorem applied_observation_shape {p : Polarity} {f : Nat} {a : TyArgs Empty p}
    (arity : a.modes ≠ []) {c : CastTable} {n : Nat} {q : Probe}
    (seen : Probe.holdsAt c n (.tycon f a) q) : ShapeProbe q := by
  rcases Applied.otherProbes a arity f c n q seen with rfl | ⟨g,m,rfl⟩ | ⟨g,k,t,rfl⟩ <;> trivial

/-- Exact test order between equally shaped argument spines. The expression
compiler never consults this order. It is a solver-side characterization of
the observations at a closed right-hand applied head. -/
def Transfer (a b : TyArgs Empty .producer) : Prop :=
  ∀ c (req : TyArgs Empty .demand), req.Valid → req.modes = b.modes →
    Applied.SlotTests c b req → Applied.SlotTests c a req

private def AppliedContext (f : Nat) (a b : TyArgs Empty .producer) (c : CastTable)
    {p : Polarity} (d : Ty Empty p) : Prop :=
  match p,d with
  | .producer,_ => True
  | .demand,d => Accepts c (.tycon f b) d → Accepts c (.tycon f a) d

private theorem transfer_context {f : Nat} {a b : TyArgs Empty .producer}
    (av : a.Valid) (arity : b.modes ≠ []) (spines : a.modes = b.modes)
    (trans : Transfer a b) (c : CastTable) {p : Polarity} (d : Ty Empty p) :
    AppliedContext f a b c d := by
  have reject {q : Probe} (no : ¬ ShapeProbe q) {d : Demand}
      (obs : Probe.holdsAt CastTable.empty 0 d q) (h : Accepts c (.tycon f b) d) : False :=
    no (applied_observation_shape arity (h.2.2 0 q obs))
  refine Ty.rec (motive_1 := fun _ d => AppliedContext f a b c d)
    (motive_2 := fun _ _ => True) (motive_3 := fun _ _ => True)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ d
  case refine_1 => intro pol k; cases k
  case refine_2 =>
    intro pol
    cases pol
    · trivial
    · exact fun h => (reject (q := .int) (fun h => h) (by simp [Probe.holdsAt,Probe.step]) h).elim
  case refine_3 =>
    intro pol
    cases pol
    · trivial
    · exact fun h => (reject (q := .bool) (fun h => h) (by simp [Probe.holdsAt,Probe.step]) h).elim
  case refine_4 =>
    intro pol
    cases pol
    · trivial
    · exact fun h => (reject (q := .unit) (fun h => h) (by simp [Probe.holdsAt,Probe.step]) h).elim
  case refine_5 =>
    intro pol
    cases pol
    · trivial
    · exact fun h => (reject (q := .int) (fun h => h) (by simp [Probe.holdsAt,Probe.step]) h).elim
  case refine_6 =>
    intro pol
    cases pol
    · trivial
    · exact fun _ => ⟨av,trivial,empty_any_mono c (.tycon f a)⟩
  case refine_7 =>
    intro pol input out hi ho
    cases pol
    · trivial
    · exact fun h => (reject (q := .call .never .trivial) (fun h => h)
        (by simp [Probe.holdsAt,Probe.step]) h).elim
  case refine_8 => intros; trivial
  case refine_9 =>
    intro l r il ir ask
    have lp : Accepts c (.tycon f b) l :=
      ⟨ask.1,ask.2.1.1,fun n q need => ask.2.2 n q (Centers.inter_observes.mpr (.inl need))⟩
    have rp : Accepts c (.tycon f b) r :=
      ⟨ask.1,ask.2.1.2,fun n q need => ask.2.2 n q (Centers.inter_observes.mpr (.inr need))⟩
    have lv := il lp
    have rv := ir rp
    exact ⟨av,ask.2.1,fun n q need =>
      (Centers.inter_observes.mp need).elim (lv.2.2 n q) (rv.2.2 n q)⟩
  case refine_10 =>
    intro pol fs hf
    cases pol
    · trivial
    · exact fun h => (reject (q := .records) (fun h => h) (by simp [Probe.holdsAt,Probe.step]) h).elim
  case refine_11 =>
    intro pol g req hr
    cases pol
    · trivial
    · intro asked
      by_cases ar : req.modes = []
      · have eq : req = .nil := by cases req <;> simp_all [TyArgs.modes]
        subst req
        exact (reject (q := .nominal g) (fun h => h) (by simp [Probe.holdsAt,Probe.step]) asked).elim
      · obtain ⟨bv,rv,eq,m,tests⟩ := (Applied.accepts_iff c f g b req ar).mp asked
        exact (Applied.accepts_iff c f g a req ar).mpr ⟨av,rv,eq,spines.trans m,trans c req rv m.symm tests⟩
  all_goals intros; trivial

/-- A valid, non-nullary applied type exposes its family and full mode list,
independently of the available casts. Other callbacks of a solver therefore
may not erase or guess this head. -/
theorem subtype_applied_iff (f g : Nat) (a b : TyArgs Empty .producer)
    (arity : b.modes ≠ []) :
    Subtype (.tycon f a) (.tycon g b) ↔
      a.Valid ∧ b.Valid ∧ f = g ∧ a.modes = b.modes ∧ Transfer a b := by
  constructor
  · intro sub
    have range := quiet_laws b
    have nonempty : (quiet b).modes ≠ [] := fun e => arity (range.1.symm.trans e)
    have head := (Applied.accepts_iff CastTable.empty f g a (quiet b) nonempty).mp
      (sub.2.2 CastTable.empty _ (quiet_accepts sub.2.1 arity CastTable.empty))
    refine ⟨sub.1,sub.2.1,head.2.2.1,head.2.2.2.1.trans range.1,?_⟩
    intro c req rv eq tests
    have before : Accepts c (.tycon g b) (.tycon g req) :=
      (Applied.accepts_iff c g g b req (fun h => arity (eq.symm.trans h))).mpr
        ⟨sub.2.1,rv,rfl,eq.symm,tests⟩
    exact ((Applied.accepts_iff c f g a req (fun h => arity (eq.symm.trans h))).mp
      (sub.2.2 c _ before)).2.2.2.2
  · rintro ⟨av,bv,rfl,modes,trans⟩
    exact ⟨av,bv,fun c d h => transfer_context av arity modes trans c d h⟩

#print axioms subtype_applied_iff
end AppliedResiduation



namespace AppliedResiduation

/-- Contravariance is tested against concrete, valid producer arguments,
with exactly the lower-depth comparison used in the frozen probe rule. -/
def ContraReads (c : CastTable) (wanted : Demand) (test : MonoTy) : Prop :=
  ∀ depth value, Applied.InputAt CastTable.empty depth value test →
    Applied.InputAt c depth value wanted

def ContraOrder (a b : Demand) : Prop :=
  ∀ (c : CastTable) (test : MonoTy), test.Valid → ContraReads c b test → ContraReads c a test

/-- Invariant endpoint probes carry their own cast table. These orders
are neither syntactic equality nor ordinary producer subtyping. -/
def LowerOrder (a b : MonoTy) : Prop :=
  ∀ test : Demand, test.Valid → (∀ c, Guarantees c b test) → ∀ c, Guarantees c a test

def UpperOrder (a b : Demand) : Prop :=
  ∀ test : MonoTy, test.Valid → (∀ c, Guarantees c test b) → ∀ c, Guarantees c test a

/-- The exact slot obligations of the same-head subtype comparison. A
constructor tag does not contribute a separate source-expression class. -/
inductive SpineOrder : TyArgs Empty .producer → TyArgs Empty .producer → Prop where
  | nil : SpineOrder .nil .nil
  | cov {a b as bs} : Subtype a b → SpineOrder as bs → SpineOrder (.cov a as) (.cov b bs)
  | contra {a b as bs} : ContraOrder a b → SpineOrder as bs → SpineOrder (.contra a as) (.contra b bs)
  | inv {loA loB hiA hiB as bs} : LowerOrder loA loB → UpperOrder hiA hiB →
      SpineOrder as bs → SpineOrder (.inv loA hiA as) (.inv loB hiB bs)
  | unused {as bs} : SpineOrder as bs → SpineOrder (.unused as) (.unused bs)

private theorem SpineOrder.modes {a b : TyArgs Empty .producer} (h : SpineOrder a b) :
    a.modes = b.modes := by
  induction h with
  | nil => rfl
  | cov sub tail ih => exact congrArg (fun xs : List Variance => Variance.covariant :: xs) ih
  | contra sub tail ih => exact congrArg (fun xs : List Variance => Variance.contravariant :: xs) ih
  | inv lo hi tail ih => exact congrArg (fun xs : List Variance => Variance.invariant :: xs) ih
  | unused tail ih => exact congrArg (fun xs : List Variance => Variance.unused :: xs) ih

private theorem SpineOrder.transfer {a b : TyArgs Empty .producer} (h : SpineOrder a b) :
    Transfer a b := by
  induction h with
  | nil =>
    intro c req valid mode passed
    cases req <;> simp [TyArgs.modes] at mode
    exact Applied.nil_holds c
  | @cov a b as bs sub tail ih =>
    intro c req valid mode passed
    cases req with
    | cov d rest =>
      have modeTail : rest.modes = bs.modes := (List.cons.inj mode).2
      obtain ⟨test,more⟩ := (Applied.cov_iff c b d bs rest).mp passed
      exact (Applied.cov_iff c a d as rest).mpr
        ⟨(sub.2.2 c d ⟨sub.2.1,valid.1,test⟩).2.2,ih c rest valid.2 modeTail more⟩
    | nil | contra | inv | unused => cases mode
  | @contra a b as bs sub tail ih =>
    intro c req valid mode passed
    cases req with
    | contra d rest =>
      have modeTail : rest.modes = bs.modes := (List.cons.inj mode).2
      obtain ⟨test,more⟩ := (Applied.contra_iff c b d bs rest).mp passed
      exact (Applied.contra_iff c a d as rest).mpr
        ⟨sub c d valid.1 test,ih c rest valid.2 modeTail more⟩
    | nil | cov | inv | unused => cases mode
  | @inv a b r s as bs lo hi tail ih =>
    intro c req valid mode passed
    cases req with
    | inv l u rest =>
      have modeTail : rest.modes = bs.modes := (List.cons.inj mode).2
      obtain ⟨testL,testR,more⟩ := (Applied.inv_iff c b l s u bs rest).mp passed
      exact (Applied.inv_iff c a l r u as rest).mpr
        ⟨lo u valid.2.1 testL,hi l valid.1 testR,ih c rest valid.2.2.2 modeTail more⟩
    | nil | cov | contra | unused => cases mode
  | @unused as bs tail ih =>
    intro c req valid mode passed
    cases req with
    | unused rest =>
      have modeTail : rest.modes = bs.modes := (List.cons.inj mode).2
      exact (Applied.unused_iff c as rest).mpr
        (ih c rest valid modeTail ((Applied.unused_iff c bs rest).mp passed))
    | nil | cov | contra | inv => cases mode

private theorem cov_split {a b : MonoTy} {as bs : TyArgs Empty .producer}
    (av : a.Valid) (bv : b.Valid) (h : Transfer (.cov a as) (.cov b bs)) :
    Subtype a b ∧ Transfer as bs := by
  constructor
  · refine ⟨av,bv,?_⟩
    intro c req honors
    have silent := quiet_laws bs
    have request : (TyArgs.cov req (quiet bs)).modes = (.cov b bs : TyArgs Empty .producer).modes :=
      congrArg (fun xs : List Variance => Variance.covariant :: xs) silent.1
    have tests := (Applied.cov_iff c b req bs (quiet bs)).mpr ⟨honors.2.2,silent.2.2 c⟩
    have target := h c (.cov req (quiet bs)) ⟨honors.2.1,silent.2.1⟩ request tests
    exact ⟨av,honors.2.1,((Applied.cov_iff c a req as (quiet bs)).mp target).1⟩
  · intro c req valid eq tests
    have passed := (Applied.cov_iff c b .any bs req).mpr ⟨empty_any_mono c b,tests⟩
    have out := h c (.cov .any req) ⟨trivial,valid⟩ (congrArg (fun xs : List Variance => Variance.covariant :: xs) eq) passed
    exact ((Applied.cov_iff c a .any as req).mp out).2

private theorem quiet_contra (c : CastTable) (a : Demand) : ContraReads c a .never := by
  intro n u need q _
  exact Casts.observes_mono CastTable.empty c (fun _ _ no => False.elim no) n u q
    (need q (never_probe _ _ _))

private theorem contra_split {a b : Demand} {as bs : TyArgs Empty .producer}
    (h : Transfer (.contra a as) (.contra b bs)) : ContraOrder a b ∧ Transfer as bs := by
  constructor
  · intro c req valid honors
    have silent := quiet_laws bs
    have tests := (Applied.contra_iff c b req bs (quiet bs)).mpr ⟨honors,silent.2.2 c⟩
    have out := h c (.contra req (quiet bs)) ⟨valid,silent.2.1⟩ (congrArg (fun xs : List Variance => Variance.contravariant :: xs) silent.1) tests
    exact ((Applied.contra_iff c a req as (quiet bs)).mp out).1
  · intro c req valid eq tests
    have passed := (Applied.contra_iff c b .never bs req).mpr ⟨quiet_contra c b,tests⟩
    have out := h c (.contra .never req) ⟨trivial,valid⟩ (congrArg (fun xs : List Variance => Variance.contravariant :: xs) eq) passed
    exact ((Applied.contra_iff c a .never as req).mp out).2

private theorem inv_split {l r : MonoTy} {d e : Demand} {as bs : TyArgs Empty .producer}
    (h : Transfer (.inv l d as) (.inv r e bs)) :
    LowerOrder l r ∧ UpperOrder d e ∧ Transfer as bs := by
  have silent := quiet_laws bs
  constructor
  · intro req valid honors
    have passed := (Applied.inv_iff CastTable.empty r .never e req bs (quiet bs)).mpr
      ⟨honors,fun c => Ground.type_never c e,silent.2.2 CastTable.empty⟩
    have out := h CastTable.empty (.inv .never req (quiet bs))
      ⟨trivial,valid,fun c => Ground.type_never c req,silent.2.1⟩
      (congrArg (fun xs : List Variance => Variance.invariant :: xs) silent.1) passed
    exact ((Applied.inv_iff CastTable.empty l .never d req as (quiet bs)).mp out).1
  · constructor
    · intro req valid honors
      have passed := (Applied.inv_iff CastTable.empty r req e .any bs (quiet bs)).mpr
        ⟨fun c => Ground.type_any c r,honors,silent.2.2 CastTable.empty⟩
      have out := h CastTable.empty (.inv req .any (quiet bs))
        ⟨valid,trivial,fun c => Ground.type_any c req,silent.2.1⟩
        (congrArg (fun xs : List Variance => Variance.invariant :: xs) silent.1) passed
      exact ((Applied.inv_iff CastTable.empty l req d .any as (quiet bs)).mp out).2.1
    · intro c req valid eq tests
      have passed := (Applied.inv_iff c r .never e .any bs req).mpr
        ⟨fun t => Ground.type_any t r,fun t => Ground.type_never t e,tests⟩
      have out := h c (.inv .never .any req)
        ⟨trivial,trivial,fun t => Ground.type_never t .any,valid⟩
        (congrArg (fun xs : List Variance => Variance.invariant :: xs) eq) passed
      exact ((Applied.inv_iff c l .never d .any as req).mp out).2.2

private theorem unused_split {as bs : TyArgs Empty .producer}
    (h : Transfer (.unused as) (.unused bs)) : Transfer as bs := by
  intro c req valid eq tests
  have out := h c (.unused req) valid (congrArg (fun xs : List Variance => Variance.unused :: xs) eq)
    ((Applied.unused_iff c bs req).mpr tests)
  exact (Applied.unused_iff c as req).mp out

private def OrderAt {p : Polarity} (a : TyArgs Empty p) : Prop :=
    match p,a with
    | .demand,_ => True
    | .producer,a => ∀ b : TyArgs Empty .producer,
      a.Valid → b.Valid → a.modes = b.modes → Transfer a b → SpineOrder a b

private theorem order_of_transfer_at {p : Polarity} (a : TyArgs Empty p) : OrderAt a := by
  refine TyArgs.rec (motive_1 := fun _ _ => True) (motive_2 := fun _ a => OrderAt a)
    (motive_3 := fun _ _ => True) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ a
  case refine_12 =>
    intro pol 
    cases pol
    · intro b av bv eq h
      cases b <;> simp [TyArgs.modes] at eq
      exact .nil
    · trivial
  case refine_13 =>
    intro pol a as hp ih
    cases pol
    · intro b av bv eq h
      cases b with
      | cov b bs =>
        obtain ⟨test,tail⟩ := cov_split av.1 bv.1 h
        exact .cov test (ih bs av.2 bv.2 (List.cons.inj eq).2 tail)
      | nil | contra | inv | unused => cases eq
    · trivial
  case refine_14 =>
    intro pol a as hp ih
    cases pol
    · intro b av bv eq h
      cases b with
      | contra b bs =>
        obtain ⟨test,tail⟩ := contra_split h
        exact .contra test (ih bs av.2 bv.2 (List.cons.inj eq).2 tail)
      | nil | cov | inv | unused => cases eq
    · trivial
  case refine_15 =>
    intro pol a r as hp hq ih
    cases pol
    · intro b av bv eq h
      cases b with
      | inv b s bs =>
        obtain ⟨lo,hi,tail⟩ := inv_split h
        exact .inv lo hi (ih bs av.2.2.2 bv.2.2.2 (List.cons.inj eq).2 tail)
      | nil | cov | contra | unused => cases eq
    · trivial
  case refine_16 =>
    intro pol as ih
    cases pol
    · intro b av bv eq h
      cases b with
      | unused bs => exact .unused (ih bs av bv (List.cons.inj eq).2 (unused_split h))
      | nil | cov | contra | inv => cases eq
    · trivial
  all_goals intros; trivial

/-- The solver may replace a comparison of two genuinely applied nominal
heads by exact componentwise obligations, even for arbitrary mixed spines.
The remaining contravariant and endpoint orders are stated explicitly;
this theorem is not a decision procedure for those orders. -/
theorem subtype_applied_slots_iff (f g : Nat) (a b : TyArgs Empty .producer)
    (arity : b.modes ≠ []) :
    Subtype (.tycon f a) (.tycon g b) ↔ a.Valid ∧ b.Valid ∧ f = g ∧ SpineOrder a b := by
  rw [subtype_applied_iff f g a b arity]
  constructor
  · rintro ⟨av,bv,same,modes,h⟩
    exact ⟨av,bv,same,order_of_transfer_at a b av bv modes h⟩
  · rintro ⟨av,bv,same,h⟩
    exact ⟨av,bv,same,h.modes,h.transfer⟩

#print axioms subtype_applied_slots_iff
end AppliedResiduation



namespace AppliedResiduation

/-- Collect the source arms that can have a specified non-nullary applied
head. Bottom supplies no arm. A producer union supplies every arm, without
identifying its branch types. This inspects types, not source expressions. -/
def collectApplied (f : Nat) (modes : List Variance) :
    {p : Polarity} → Ty Empty p → Option (List (TyArgs Empty .producer))
  | .producer,.never => some []
  | .producer,.union l r => do
    let a ← collectApplied f modes l
    let b ← collectApplied f modes r
    pure (a++b)
  | .producer,.tycon g as =>
    if g = f ∧ as.modes = modes then some [as] else none
  | _,_ => none

private theorem read_applied_head (f : Nat) (b : TyArgs Empty .producer)
    (bv : b.Valid) (arity : b.modes ≠ []) (x : MonoTy)
    (below : Subtype x (.tycon f b)) :
    Probe.holdsAt CastTable.empty 0 x (.applied f b.modes) := by
  have quietMode : (quiet b).modes = b.modes := (quiet_laws b).1
  have silent := quiet_accepts (f := f) bv arity CastTable.empty
  exact (below.2.2 CastTable.empty _ silent).2.2 0 _
    ((Applied.appliedHead CastTable.empty 0 f f (quiet b) b.modes).mpr
      ⟨fun h => arity (quietMode.symm.trans h),rfl,quietMode⟩)

private def AppliedSourceAt (f : Nat) (b : TyArgs Empty .producer)
    {p : Polarity} (x : Ty Empty p) : Prop :=
  match p,x with
  | .demand,_ => True
  | .producer,x =>
    Subtype x (.tycon f b) ↔ ∃ parts,
      collectApplied f b.modes x = some parts ∧ ∀ a ∈ parts, a.Valid ∧ SpineOrder a b

private theorem join_collect (f : Nat) (modes : List Variance) (a b : MonoTy)
    (out : List (TyArgs Empty .producer)) :
    collectApplied f modes (.union a b) = some out ↔
      ∃ l r, collectApplied f modes a = some l ∧ collectApplied f modes b = some r ∧ l++r = out := by
  cases l : collectApplied f modes a <;> cases r : collectApplied f modes b <;>
    simp [collectApplied,l,r]

private theorem applied_source_at (f : Nat) (b : TyArgs Empty .producer)
    (bv : b.Valid) (arity : b.modes ≠ []) {p : Polarity} (x : Ty Empty p) :
    AppliedSourceAt f b x := by
  have noHead (t : MonoTy) (blocked : ¬ Probe.holdsAt CastTable.empty 0 t (.applied f b.modes)) :
      ¬ Subtype t (.tycon f b) := fun h => blocked (read_applied_head f b bv arity t h)
  refine Ty.rec (motive_1 := fun _ x => AppliedSourceAt f b x)
    (motive_2 := fun _ _ => True) (motive_3 := fun _ _ => True)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ x
  case refine_1 => intro pol name; cases name
  case refine_2 =>
    intro pol
    cases pol
    · change (Subtype (.int : MonoTy) (.tycon f b) ↔ _)
      simp [noHead .int (fun h => h),collectApplied]
    · trivial
  case refine_3 =>
    intro pol
    cases pol
    · change (Subtype (.bool : MonoTy) (.tycon f b) ↔ _)
      simp [noHead .bool (fun h => h),collectApplied]
    · trivial
  case refine_4 =>
    intro pol
    cases pol
    · change (Subtype (.unit : MonoTy) (.tycon f b) ↔ _)
      simp [noHead .unit (fun h => h),collectApplied]
    · trivial
  case refine_6 =>
    intro pol
    cases pol
    · change (Subtype (.any : MonoTy) (.tycon f b) ↔ _)
      simp [noHead .any (fun h => h),collectApplied]
    · trivial
  case refine_5 =>
    intro pol
    cases pol
    · change (Subtype (.never : MonoTy) (.tycon f b) ↔ _)
      constructor
      · intro _
        exact ⟨[],rfl,by simp⟩
      · intro _
        exact ⟨trivial,bv,fun c d h => ⟨trivial,h.2.1,fun n q _ => never_probe c n q⟩⟩
    · trivial
  case refine_7 =>
    intro pol dom out ia io
    cases pol
    · change (Subtype (.arrow dom out : MonoTy) (.tycon f b) ↔ _)
      simp [noHead (.arrow dom out) (fun h => h),collectApplied]
    · trivial
  case refine_8 =>
    intro l r left right
    change Subtype (.union l r) (.tycon f b) ↔ _
    change Subtype l (.tycon f b) ↔ _ at left
    change Subtype r (.tycon f b) ↔ _ at right
    rw [DeferredCase.subtype_union_iff]
    constructor
    · rintro ⟨fitL,fitR⟩
      obtain ⟨ls,lf,lv⟩ := left.mp fitL
      obtain ⟨rs,rf,rv⟩ := right.mp fitR
      refine ⟨ls++rs,(join_collect f b.modes l r _).mpr ⟨ls,rs,lf,rf,rfl⟩,?_⟩
      intro x seen
      exact (List.mem_append.mp seen).elim (lv x) (rv x)
    · rintro ⟨whole,emit,good⟩
      obtain ⟨ls,rs,lf,rf,rfl⟩ := (join_collect f b.modes l r _).mp emit
      exact ⟨left.mpr ⟨ls,lf,fun x h => good x (List.mem_append_left _ h)⟩,
        right.mpr ⟨rs,rf,fun x h => good x (List.mem_append_right _ h)⟩⟩
  case refine_9 => intros; trivial
  case refine_10 =>
    intro pol fs ih
    cases pol
    · change (Subtype (.record fs : MonoTy) (.tycon f b) ↔ _)
      simp [noHead (.record fs) (fun h => h),collectApplied]
    · trivial
  case refine_11 =>
    intro pol g as ih
    cases pol
    · change Subtype (.tycon g as) (.tycon f b) ↔ _
      rw [subtype_applied_slots_iff g f as b arity]
      constructor
      · rintro ⟨av,_,family,slots⟩
        have ok : g = f ∧ as.modes = b.modes := ⟨family,slots.modes⟩
        refine ⟨[as],?_,?_⟩
        · simp [collectApplied,ok]
        · intro a hit
          cases List.mem_singleton.mp hit
          exact ⟨av,slots⟩
      · rintro ⟨out,emits,good⟩
        by_cases ok : g = f ∧ as.modes = b.modes
        · have eq : [as] = out := Option.some.inj (by simpa [collectApplied,ok] using emits)
          subst out
          have h := good as (.head _)
          exact ⟨h.1,bv,ok.1,h.2⟩
        · simp [collectApplied,ok] at emits
    · trivial
  all_goals intros; trivial

/-- A closed comparison to a genuine applied constructor can be reduced
without examining arbitrary source-expression shapes or arbitrary whole
demand types. Every producer union arm survives as its own obligation. -/
theorem subtype_to_applied_collect_iff (f : Nat) (b : TyArgs Empty .producer)
    (bv : b.Valid) (arity : b.modes ≠ []) (x : MonoTy) :
    Subtype x (.tycon f b) ↔ ∃ parts,
      collectApplied f b.modes x = some parts ∧ ∀ a ∈ parts, a.Valid ∧ SpineOrder a b :=
  applied_source_at f b bv arity x

#print axioms subtype_to_applied_collect_iff
end AppliedResiduation



namespace AppliedResiduation

private theorem observe_trivial {p : Polarity} (c : CastTable) (n : Nat) (t : Ty Empty p) :
    Probe.holdsAt c n t .trivial := by
  cases n <;> cases t <;> trivial

private theorem arrow_accepts_parts (c : CastTable) (a : Demand) (b u : MonoTy) (d : Demand) :
    Accepts c (.arrow a b) (.arrow u d) ↔
      a.Valid ∧ u.Valid ∧ ContraReads c a u ∧ Accepts c b d := by
  constructor
  · intro h
    refine ⟨h.1.1,h.2.1.1,?_,h.1.2,h.2.1.2,?_⟩
    · intro n x v
      exact (h.2.2 (n+1) (.call x .trivial) ⟨v,observe_trivial CastTable.empty (n+1) d⟩).1
    · intro n q wanted
      cases n with
      | zero => exact (h.2.2 0 (.call .never q) ⟨trivial,wanted⟩).2
      | succ n =>
        exact (h.2.2 (n+1) (.call .never q) ⟨fun probe _ => never_probe _ _ probe,wanted⟩).2
  · rintro ⟨av,uv,reads,out⟩
    refine ⟨⟨av,out.1⟩,⟨uv,out.2.1⟩,?_⟩
    intro n test need
    cases test <;> try (cases n <;> exact need)
    case call value q =>
      cases n with
      | zero => exact ⟨trivial,out.2.2 0 q need.2⟩
      | succ k => exact ⟨reads k value need.1,out.2.2 (k+1) q need.2⟩

private def ArrowContext (a c : Demand) (b d : MonoTy) (table : CastTable)
    {p : Polarity} (test : Ty Empty p) : Prop :=
  match p,test with
  | .producer,_ => True
  | .demand,test => Accepts table (.arrow c d) test → Accepts table (.arrow a b) test

private theorem arrow_context {a c : Demand} {b d : MonoTy} (av : a.Valid)
    (one : ContraOrder a c) (out : Subtype b d) (table : CastTable)
    {p : Polarity} (test : Ty Empty p) : ArrowContext a c b d table test := by
  have reject {q : Probe} (no : ¬ Probe.holdsAt table 0 (.arrow c d : MonoTy) q)
      {req : Demand} (seen : Probe.holdsAt CastTable.empty 0 req q)
      (asked : Accepts table (.arrow c d) req) : False :=
    no (asked.2.2 0 q seen)
  refine Ty.rec (motive_1 := fun _ t => ArrowContext a c b d table t)
    (motive_2 := fun _ _ => True) (motive_3 := fun _ _ => True)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ test
  case refine_1 => intro pol k; cases k
  case refine_2 =>
    intro pol
    cases pol
    · trivial
    · exact fun h => (reject (q := .int) (fun u => u) (by simp [Probe.holdsAt,Probe.step]) h).elim
  case refine_3 =>
    intro pol
    cases pol
    · trivial
    · exact fun h => (reject (q := .bool) (fun u => u) (by simp [Probe.holdsAt,Probe.step]) h).elim
  case refine_4 =>
    intro pol
    cases pol
    · trivial
    · exact fun h => (reject (q := .unit) (fun u => u) (by simp [Probe.holdsAt,Probe.step]) h).elim
  case refine_5 =>
    intro pol
    cases pol
    · trivial
    · exact fun h => (reject (q := .int) (fun u => u) (by simp [Probe.holdsAt,Probe.step]) h).elim
  case refine_6 =>
    intro pol
    cases pol
    · trivial
    · exact fun _ => ⟨⟨av,out.1⟩,trivial,empty_any_mono table (.arrow a b)⟩
  case refine_7 =>
    intro pol u v ihU ihV
    cases pol
    · trivial
    · intro h
      obtain ⟨cv,uv,read,lower⟩ := (arrow_accepts_parts table c d u v).mp h
      exact (arrow_accepts_parts table a b u v).mpr
        ⟨av,uv,one table u uv read,out.2.2 table v lower⟩
  case refine_8 => intros; trivial
  case refine_9 =>
    intro l r il ir h
    have left : Accepts table (.arrow c d) l :=
      ⟨h.1,h.2.1.1,fun n q need => h.2.2 n q (Centers.inter_observes.mpr (.inl need))⟩
    have right : Accepts table (.arrow c d) r :=
      ⟨h.1,h.2.1.2,fun n q need => h.2.2 n q (Centers.inter_observes.mpr (.inr need))⟩
    have gotl := il left
    have gotr := ir right
    exact ⟨gotl.1,h.2.1,fun n q need =>
      (Centers.inter_observes.mp need).elim (gotl.2.2 n q) (gotr.2.2 n q)⟩
  case refine_10 =>
    intro pol fields ih
    cases pol
    · trivial
    · exact fun h => (reject (q := .records) (fun u => u) (by simp [Probe.holdsAt,Probe.step]) h).elim
  case refine_11 =>
    intro pol g args ih
    cases pol
    · trivial
    · intro h
      by_cases ar : args.modes = []
      · have eq : args = .nil := by cases args <;> simp_all [TyArgs.modes]
        subst args
        exact (reject (q := .nominal g) (fun u => u) (by simp [Probe.holdsAt,Probe.step]) h).elim
      · have head := (Applied.appliedHead CastTable.empty 0 g g args args.modes).mpr ⟨ar,rfl,rfl⟩
        exact (reject (q := .applied g args.modes) (fun u => u) head h).elim
  all_goals intros; trivial

/-- Exact arrow-domain and arrow-output decomposition, with the domain
read order dictated by the same probe semantics as a contravariant slot. -/
theorem subtype_arrow_slots_iff (a c : Demand) (b d : MonoTy) :
    Subtype (.arrow a b) (.arrow c d) ↔
      a.Valid ∧ c.Valid ∧ ContraOrder a c ∧ Subtype b d := by
  constructor
  · intro h
    refine ⟨h.1.1,h.2.1.1,?_,h.1.2,h.2.1.2,?_⟩
    · intro table u uv read
      have sound : Accepts table (.arrow c d) (.arrow u (.any : Demand)) :=
        (arrow_accepts_parts table c d u .any).mpr
          ⟨h.2.1.1,uv,read,h.2.1.2,trivial,empty_any_mono table d⟩
      exact ((arrow_accepts_parts table a b u .any).mp (h.2.2 table _ sound)).2.2.1
    · intro table v got
      have sound : Accepts table (.arrow c d) (.arrow .never v) :=
        (arrow_accepts_parts table c d .never v).mpr
          ⟨h.2.1.1,trivial,quiet_contra table c,got⟩
      exact ((arrow_accepts_parts table a b .never v).mp (h.2.2 table _ sound)).2.2.2
  · rintro ⟨av,cv,read,out⟩
    exact ⟨⟨av,out.1⟩,⟨cv,out.2.1⟩,fun table test h =>
      arrow_context av read out table test h⟩

#print axioms subtype_arrow_slots_iff
end AppliedResiduation



namespace AppliedResiduation

/-- Separate the three semantic questions a mixed slot can pose. A future
open solver must justify its answers to these orders independently. -/
structure SlotDeciders where
  positive : MonoTy → MonoTy → Bool
  contravariant : Demand → Demand → Bool
  lower : MonoTy → MonoTy → Bool
  upper : Demand → Demand → Bool

def SlotDeciders.Exact (d : SlotDeciders) : Prop :=
  (∀ a b, d.positive a b = true ↔ Subtype a b) ∧
  (∀ a b, d.contravariant a b = true ↔ ContraOrder a b) ∧
  (∀ a b, d.lower a b = true ↔ LowerOrder a b) ∧
  (∀ a b, d.upper a b = true ↔ UpperOrder a b)

/-- Finite structural part of a closed applied row. The callbacks are not
implemented here. The false branches express actual mode mismatches. -/
def checkSpine (d : SlotDeciders) :
    TyArgs Empty .producer → TyArgs Empty .producer → Bool
  | .nil,.nil => true
  | .cov a as,.cov b bs => d.positive a b && checkSpine d as bs
  | .contra a as,.contra b bs => d.contravariant a b && checkSpine d as bs
  | .inv l h as,.inv m k bs => d.lower l m && (d.upper h k && checkSpine d as bs)
  | .unused as,.unused bs => checkSpine d as bs
  | _,_ => false

private def CheckSoundAt (d : SlotDeciders) {p : Polarity} (a : TyArgs Empty p) : Prop :=
  match p,a with
  | .producer,a => ∀ b, checkSpine d a b = true → SpineOrder a b
  | .demand,_ => True

private theorem checkSpine_sound_at (d : SlotDeciders) (rules : d.Exact)
    {p : Polarity} (a : TyArgs Empty p) : CheckSoundAt d a := by
  refine TyArgs.rec (motive_1 := fun _ _ => True) (motive_2 := fun _ a => CheckSoundAt d a)
    (motive_3 := fun _ _ => True) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ a
  case refine_12 =>
    intro pol
    cases pol
    · intro b yes
      cases b <;> simp [checkSpine] at yes
      exact .nil
    · trivial
  case refine_13 =>
    intro pol a as hp ih
    cases pol
    · intro b yes
      cases b with
      | cov b bs =>
        have eq : d.positive a b = true ∧ checkSpine d as bs = true := by
          simpa only [checkSpine,Bool.and_eq_true] using yes
        exact .cov ((rules.1 a b).mp eq.1) (ih bs eq.2)
      | nil | contra | inv | unused => simp [checkSpine] at yes
    · trivial
  case refine_14 =>
    intro pol a as hp ih
    cases pol
    · intro b yes
      cases b with
      | contra b bs =>
        have eq : d.contravariant a b = true ∧ checkSpine d as bs = true := by
          simpa only [checkSpine,Bool.and_eq_true] using yes
        exact .contra ((rules.2.1 a b).mp eq.1) (ih bs eq.2)
      | nil | cov | inv | unused => simp [checkSpine] at yes
    · trivial
  case refine_15 =>
    intro pol l h as hp hq ih
    cases pol
    · intro b yes
      cases b with
      | inv r k bs =>
        have eq : d.lower l r = true ∧ d.upper h k = true ∧ checkSpine d as bs = true := by
          simpa only [checkSpine,Bool.and_eq_true] using yes
        exact .inv ((rules.2.2.1 l r).mp eq.1) ((rules.2.2.2 h k).mp eq.2.1) (ih bs eq.2.2)
      | nil | cov | contra | unused => simp [checkSpine] at yes
    · trivial
  case refine_16 =>
    intro pol as ih
    cases pol
    · intro b yes
      cases b with
      | unused bs =>
        exact .unused (ih bs (by simpa only [checkSpine] using yes))
      | nil | cov | contra | inv => simp [checkSpine] at yes
    · trivial
  all_goals intros; trivial

private theorem checkSpine_sound (d : SlotDeciders) (witness : d.Exact)
    (a b : TyArgs Empty .producer) (yes : checkSpine d a b = true) :
    SpineOrder a b := checkSpine_sound_at d witness a b yes

private theorem checkSpine_complete (d : SlotDeciders) (witness : d.Exact)
    {a b : TyArgs Empty .producer} (h : SpineOrder a b) : checkSpine d a b = true := by
  induction h with
  | nil => simp [checkSpine]
  | cov h t ih => simpa only [checkSpine] using (Bool.and_eq_true_iff.mpr ⟨(witness.1 _ _).mpr h,ih⟩)
  | @contra a b as bs h t ih =>
    rw [checkSpine.eq_3 d a as b bs]
    exact Bool.and_eq_true_iff.mpr ⟨(witness.2.1 _ _).mpr h,ih⟩
  | inv l u t ih =>
    simpa only [checkSpine] using (Bool.and_eq_true_iff.mpr ⟨(witness.2.2.1 _ _).mpr l,Bool.and_eq_true_iff.mpr ⟨(witness.2.2.2 _ _).mpr u,ih⟩⟩)
  | unused t ih => simpa only [checkSpine] using ih

theorem checkSpine_iff (d : SlotDeciders) (ok : d.Exact) (a b : TyArgs Empty .producer) :
    checkSpine d a b = true ↔ SpineOrder a b :=
  ⟨checkSpine_sound d ok a b,checkSpine_complete d ok⟩

private theorem validArgs_exact {p : Polarity} (b : TyArgs Empty p) :
    Ground.validArgs b = true ↔ b.Valid :=
  Ground.valid_iff (.tycon 0 b)

/-- The common finite collector for a closed row with an applied head. -/
def checkAppliedBy (test : TyArgs Empty .producer → Bool) (f : Nat)
    (b : TyArgs Empty .producer) (a : MonoTy) :=
  Ground.validArgs b &&
    match collectApplied f b.modes a with
    | none => false
    | some parts => parts.all (fun t => Ground.validArgs t && test t)

theorem checkAppliedBy_iff (test : TyArgs Empty .producer → Bool)
    (f : Nat) (b : TyArgs Empty .producer) (nonempty : b.modes ≠ []) (a : MonoTy)
    (ok : ∀ t, test t = true ↔ SpineOrder t b) :
    checkAppliedBy test f b a = true ↔ Subtype a (.tycon f b) := by
  constructor
  · intro yes
    unfold checkAppliedBy at yes
    obtain ⟨safe,all⟩ := Bool.and_eq_true_iff.mp yes
    have bv := (validArgs_exact b).mp safe
    cases c : collectApplied f b.modes a with
    | none => simp [c] at all
    | some ps =>
      apply (subtype_to_applied_collect_iff f b bv nonempty a).mpr
      refine ⟨ps,c,?_⟩
      intro t h
      rw [c] at all
      obtain ⟨valid,tail⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp all t h)
      exact ⟨(validArgs_exact t).mp valid,(ok t).mp tail⟩
  · intro h
    obtain ⟨ps,read,parts⟩ := (subtype_to_applied_collect_iff f b h.2.1 nonempty a).mp h
    unfold checkAppliedBy
    rw [read]
    exact Bool.and_eq_true_iff.mpr ⟨(validArgs_exact b).mpr h.2.1,
      List.all_eq_true.mpr (fun t mem => Bool.and_eq_true_iff.mpr
        ⟨(validArgs_exact t).mpr (parts t mem).1,(ok t).mpr (parts t mem).2⟩)⟩

/-- The closed row with a non-nullary nominal right-hand head, once the
comparison callbacks are supplied. The row has no recognizer on the
original source expression and no search cutoff. -/
def checkClosedApplied (d : SlotDeciders) (f : Nat) (b : TyArgs Empty .producer) (a : MonoTy) : Bool :=
  checkAppliedBy (fun t => checkSpine d t b) f b a

theorem checkClosedApplied_iff (d : SlotDeciders) (ok : d.Exact) (f : Nat)
    (b : TyArgs Empty .producer) (nonempty : b.modes ≠ []) (a : MonoTy) :
    checkClosedApplied d f b a = true ↔ Subtype a (.tycon f b) :=
  checkAppliedBy_iff _ f b nonempty a (fun t => checkSpine_iff d ok t b)

/-- Erasing the independent table in an invariant endpoint by substituting
ordinary producer subtyping is too strong. This is an exact representation
boundary, not a subtype failure of the invariant application. -/
theorem lower_order_is_not_subtype :
    LowerOrder (.any : MonoTy) twoHeads ∧ ¬ Subtype (.any : MonoTy) twoHeads := by
  refine ⟨?_,empty_table_does_not_decide_producer_subtyping.2⟩
  intro d dv every
  have x : Accepts CastTable.empty twoHeads d := ⟨⟨trivial,trivial⟩,dv,every CastTable.empty⟩
  have y := (empty_table_does_not_decide_producer_subtyping.1 d).mp x
  exact (Ground.closed_polar_all_iff _ _).mp y.2.2

/-- An Int demand does accept the producer Int|Bool after the chosen cast,
but this does not characterize the corresponding contravariant test over
all possible argument probes at that same ambient table. -/
theorem contrast_accepts_and_contra_reads :
    Accepts onlyBoolToInt twoHeads (.int : Demand) ∧
      ¬ ContraReads onlyBoolToInt .int twoHeads := by
  constructor
  · refine ⟨⟨trivial,trivial⟩,trivial,?_⟩
    intro n q h
    cases n <;> cases q <;> simp [Probe.holdsAt,Probe.step,CastTable.empty,onlyBoolToInt] at h ⊢
  · intro transfer
    have passes : Applied.InputAt CastTable.empty 0 (.any : MonoTy) twoHeads := by
      intro q h
      cases q <;> simp [Probe.holdsAt,Probe.step,CastTable.empty] at h ⊢
    exact transfer 0 .any passes .int (by simp [Probe.holdsAt,Probe.step])

#print axioms checkSpine_iff
#print axioms checkClosedApplied_iff
#print axioms lower_order_is_not_subtype
#print axioms contrast_accepts_and_contra_reads
end AppliedResiduation



namespace AppliedResiduation

theorem lower_mirror_iff (a b : MonoTy) (test : Demand) (mirror : Mirrored b test) :
    LowerOrder a b ↔ Ground.guarantees a test = true := by
  rw [Ground.guarantees_all_iff]
  constructor
  · intro h
    exact h test mirror.2.1 (fun c n q given => (mirror.2.2 c n q).mpr given)
  · intro h d valid source c n q given
    exact h c n q ((mirror.2.2 c n q).mp (source c n q given))

theorem upper_mirror_iff (a b : Demand) (test : MonoTy) (mirror : Mirrored test b) :
    UpperOrder a b ↔ Ground.guarantees test a = true := by
  rw [Ground.guarantees_all_iff]
  constructor
  · intro h
    exact h test mirror.1 (fun c n q given => (mirror.2.2 c n q).mpr given)
  · intro h t valid source c n q given
    exact source c n q ((mirror.2.2 c n q).mp (h c n q given))

/-- A reflected domain makes the quantification over caller probes exact
with one closed producer-to-demand comparison. An arbitrary domain is
not silently replaced with a mirror. -/
theorem contra_mirror_iff (a b : Demand) (test : MonoTy) (mirror : Mirrored test b) :
    ContraOrder a b ↔ Ground.guarantees test a = true := by
  rw [Ground.guarantees_empty_iff]
  constructor
  · intro h
    have honors : ContraReads CastTable.empty b test :=
      fun n v given q need => given q ((mirror.2.2 _ n q).mpr need)
    have moved := h CastTable.empty test mirror.1 honors
    intro n q need
    exact moved n test (fun _ need => need) q need
  · intro h c u valid honors n v fits q need
    exact honors n v fits q ((mirror.2.2 _ n q).mp (h n q need))

/-- Closed target components accompanied by actual mirror certificates.
The invariant lower and upper components get separate certificates. This
does not equate the endpoints with one another. -/
inductive AnchoredSpine : TyArgs Empty .producer → Type where
  | nil : AnchoredSpine .nil
  | cov {t tail} (test : Demand) : Mirrored t test → AnchoredSpine tail → AnchoredSpine (.cov t tail)
  | contra {t tail} (test : MonoTy) : Mirrored test t → AnchoredSpine tail → AnchoredSpine (.contra t tail)
  | inv {l u tail} (asDemand : Demand) (asProducer : MonoTy) :
      Mirrored l asDemand → Mirrored asProducer u → AnchoredSpine tail → AnchoredSpine (.inv l u tail)
  | unused {tail} : AnchoredSpine tail → AnchoredSpine (.unused tail)

def checkAnchoredSpine : {b : TyArgs Empty .producer} → AnchoredSpine b →
    TyArgs Empty .producer → Bool
  | _,.nil,.nil => true
  | _,.cov test _ k,.cov a as => Ground.accepts a test && checkAnchoredSpine k as
  | _,.contra test _ k,.contra a as => Ground.guarantees test a && checkAnchoredSpine k as
  | _,.inv low high _ _ k,.inv l u as =>
      Ground.guarantees l low && (Ground.guarantees high u && checkAnchoredSpine k as)
  | _,.unused k,.unused as => checkAnchoredSpine k as
  | _,_,_ => false

theorem checkAnchoredSpine_iff {b : TyArgs Empty .producer} (cert : AnchoredSpine b)
    (a : TyArgs Empty .producer) :
    checkAnchoredSpine cert a = true ↔ SpineOrder a b := by
  induction cert generalizing a with
  | nil =>
    cases a
    · constructor
      · intro _
        exact .nil
      · intro _
        simp [checkAnchoredSpine]
    all_goals
      constructor
      · intro bad
        simp [checkAnchoredSpine] at bad
      · intro h
        cases h
  | @cov target tail test h cert ih =>
    cases a with
    | cov a as =>
      have eval : checkAnchoredSpine (.cov test h cert) (.cov a as) =
          (Ground.accepts a test && checkAnchoredSpine cert as) :=
        checkAnchoredSpine.eq_2 ..
      rw [eval,Bool.and_eq_true,← Ground.mirrored_subtype_iff a target test h,ih]
      exact ⟨fun ⟨hs,ht⟩ => .cov hs ht,fun z => by cases z; exact ⟨‹Subtype _ _›,‹SpineOrder _ _›⟩⟩
    | nil | contra | inv | unused =>
      constructor
      · intro bad
        simp [checkAnchoredSpine] at bad
      · intro h
        cases h
  | @contra target tail test h cert ih =>
    cases a with
    | contra a as =>
      have eval : checkAnchoredSpine (.contra test h cert) (.contra a as) =
          (Ground.guarantees test a && checkAnchoredSpine cert as) :=
        checkAnchoredSpine.eq_3 ..
      rw [eval,Bool.and_eq_true,← contra_mirror_iff a target test h,ih]
      exact ⟨fun ⟨hs,ht⟩ => .contra hs ht,fun z => by cases z; exact ⟨‹ContraOrder _ _›,‹SpineOrder _ _›⟩⟩
    | nil | cov | inv | unused =>
      constructor
      · intro bad
        simp [checkAnchoredSpine] at bad
      · intro h
        cases h
  | @inv l u tail lo hi hl hu cert ih =>
    cases a with
    | inv a b as =>
      have eval : checkAnchoredSpine (.inv lo hi hl hu cert) (.inv a b as) =
          (Ground.guarantees a lo && (Ground.guarantees hi b && checkAnchoredSpine cert as)) :=
        checkAnchoredSpine.eq_4 ..
      rw [eval,Bool.and_eq_true,Bool.and_eq_true,← lower_mirror_iff a l lo hl,
        ← upper_mirror_iff b u hi hu,ih]
      exact ⟨fun ⟨ht₁,ht₂,ht⟩ => .inv ht₁ ht₂ ht,
        fun z => by cases z; exact ⟨‹LowerOrder _ _›,‹UpperOrder _ _›,‹SpineOrder _ _›⟩⟩
    | nil | cov | contra | unused =>
      constructor
      · intro bad
        simp [checkAnchoredSpine] at bad
      · intro h
        cases h
  | @unused tail cert ih =>
    cases a with
    | unused as =>
      rw [checkAnchoredSpine.eq_5,ih]
      exact ⟨fun h => .unused h,fun h => by cases h; assumption⟩
    | nil | cov | contra | inv =>
      constructor
      · intro bad
        simp [checkAnchoredSpine] at bad
      · intro h
        cases h

/-- A concrete Boolean subtype decision for a closed genuinely applied
target with supplied mirror certificates. It never rejects a target merely
because a certificate was not provided. -/
def checkAnchoredApplied (f : Nat) {b : TyArgs Empty .producer}
    (cert : AnchoredSpine b) (a : MonoTy) : Bool :=
  checkAppliedBy (checkAnchoredSpine cert) f b a

theorem checkAnchoredApplied_iff (f : Nat) {b : TyArgs Empty .producer}
    (cert : AnchoredSpine b) (h : b.modes ≠ []) (a : MonoTy) :
    checkAnchoredApplied f cert a = true ↔ Subtype a (.tycon f b) :=
  checkAppliedBy_iff _ f b h a (checkAnchoredSpine_iff cert)

/-- Build certificates from a written annotation and the actual mirror
certificates of its assigned parameters. The algorithm does not ask that
an arbitrary coherent assignment be mirrored. -/
def annotationAnchors {n : Nat} (x : Assignment n)
    (params : ∀ i, Mirrored (x .producer i) (x .demand i))
    (args : List (Variance × AnnotationTy (Fin n))) :
    AnchoredSpine (argView x .producer args) := by
  cases args with
  | nil => exact .nil
  | cons head tail =>
    obtain ⟨v,t⟩ := head
    have more := annotationAnchors x params tail
    have both := annotation_mirrored x params t
    cases v
    · exact .cov _ both more
    · exact .contra _ both more
    · exact .inv _ _ both both more
    · exact .unused more
termination_by structural args

private theorem annotated_modes {n : Nat} (x : Assignment n)
    (args : List (Variance × AnnotationTy (Fin n))) :
    (argView x .producer args).modes = args.map Prod.fst := by
  induction args with
  | nil => rfl
  | cons front tail ih =>
    obtain ⟨v,t⟩ := front
    cases v <;> exact congrArg (List.cons _) ih

/-- No opaque decision callback is needed for this closed, certified
annotation fragment. Arbitrary open schemes still require a solver. -/
def checkAnnotatedApplied {n : Nat} (f : Nat) (x : Assignment n)
    (params : ∀ i, Mirrored (x .producer i) (x .demand i))
    (args : List (Variance × AnnotationTy (Fin n))) (a : MonoTy) : Bool :=
  checkAnchoredApplied f (annotationAnchors x params args) a

theorem checkAnnotatedApplied_iff {n : Nat} (f : Nat) (x : Assignment n)
    (params : ∀ i, Mirrored (x .producer i) (x .demand i))
    (args : List (Variance × AnnotationTy (Fin n))) (written : args ≠ []) (a : MonoTy) :
    checkAnnotatedApplied f x params args a = true ↔
      Subtype a (((AnnotationTy.applied f args).toTy .producer).subst x) := by
  have arity : (argView x .producer args).modes ≠ [] := by
    rw [annotated_modes]
    intro h
    exact written (List.map_eq_nil_iff.mp h)
  exact checkAnchoredApplied_iff f (annotationAnchors x params args) arity a

#print axioms lower_mirror_iff
#print axioms upper_mirror_iff
#print axioms contra_mirror_iff
#print axioms checkAnchoredApplied_iff
#print axioms checkAnnotatedApplied_iff
end AppliedResiduation



namespace AppliedResiduation

private def VisibleValid {p : Polarity} (fs : RecordTy Empty p) : Prop :=
    ∀ key t, fs.Valid → Ground.fieldAt fs key = some t → t.Valid

private theorem field_value_valid_at {p : Polarity} (fs : RecordTy Empty p) : VisibleValid fs := by
  refine RecordTy.rec (motive_1 := fun _ _ => True) (motive_2 := fun _ _ => True)
    (motive_3 := fun _ f => VisibleValid f)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ fs
  case refine_17 =>
    intro p key t v found
    cases found
  case refine_18 =>
    intro p j a tail ha ih key t v found
    by_cases eq : j = key
    · have h : a = t := Option.some.inj (by simpa [Ground.fieldAt,eq] using found)
      exact h ▸ v.1
    · have hit : Ground.fieldAt tail key = some t := by simpa [Ground.fieldAt,eq] using found
      exact ih key t v.2 hit
  all_goals intros; trivial

private theorem field_value_valid {p : Polarity} (fs : RecordTy Empty p) (key : Nat)
    (t : Ty Empty p) (v : fs.Valid) (found : Ground.fieldAt fs key = some t) :
    t.Valid := field_value_valid_at fs key t v found

private def FieldContext (c : CastTable) (as : RecordTy Empty .producer)
    (req : RecordTy Empty .demand) : Prop :=
  ∀ j demand, Ground.fieldAt req j = some demand →
    ∃ value, Ground.fieldAt as j = some value ∧ Accepts c value demand

private theorem record_accepts_parts (c : CastTable) (a : RecordTy Empty .producer)
    (b : RecordTy Empty .demand) :
    Accepts c (.record a) (.record b) ↔ a.Valid ∧ b.Valid ∧ FieldContext c a b := by
  constructor
  · intro h
    refine ⟨h.1,h.2.1,?_⟩
    intro j req found
    have target := (Ground.readField b j CastTable.empty 0 .trivial).mpr
      ⟨req,found,observe_trivial _ _ req⟩
    obtain ⟨t,atT,_⟩ := (Ground.readField a j c 0 .trivial).mp (h.2.2 0 _ target)
    refine ⟨t,atT,field_value_valid a j t h.1 atT,field_value_valid b j req h.2.1 found,?_⟩
    intro n q need
    have seen := (Ground.readField b j CastTable.empty n q).mpr ⟨req,found,need⟩
    obtain ⟨alt,lookup,pass⟩ := (Ground.readField a j c n q).mp (h.2.2 n _ seen)
    cases Option.some.inj (atT.symm.trans lookup)
    exact pass
  · rintro ⟨av,bv,field⟩
    refine ⟨av,bv,?_⟩
    intro n q need
    cases q <;> try (cases n <;> exact need)
    case field j probe =>
      obtain ⟨req,found,ask⟩ := (Ground.readField b j CastTable.empty n probe).mp need
      obtain ⟨t,look,fit⟩ := field j req found
      exact (Ground.readField a j c n probe).mpr ⟨t,look,fit.2.2 n probe ask⟩

/-- Only the first visible occurrence of each required field is a comparison
obligation. All fields, including shadowed ones, still have to be valid. -/
def FieldOrder (a b : RecordTy Empty .producer) : Prop :=
  ∀ j target, Ground.fieldAt b j = some target →
    ∃ value, Ground.fieldAt a j = some value ∧ Subtype value target

private theorem asks_one_field (c : CastTable) (b : RecordTy Empty .producer)
    (bv : b.Valid) (j : Nat) (t : MonoTy) (found : Ground.fieldAt b j = some t)
    (d : Demand) (yes : Accepts c t d) :
    Accepts c (.record b) (.record (.cons j d .nil)) := by
  apply (record_accepts_parts c b (.cons j d .nil)).mpr
  refine ⟨bv,⟨yes.2.1,trivial⟩,?_⟩
  intro key req hit
  by_cases same : j = key
  · subst key
    have h : d = req := Option.some.inj (by simpa [Ground.fieldAt] using hit)
    subst req
    exact ⟨t,found,yes⟩
  · simp [Ground.fieldAt,same] at hit

private theorem extract_one_field (c : CastTable) (a : RecordTy Empty .producer)
    (j : Nat) (d : Demand) (h : Accepts c (.record a) (.record (.cons j d .nil))) :
    ∃ value, Ground.fieldAt a j = some value ∧ Accepts c value d :=
  ((record_accepts_parts c a (.cons j d .nil)).mp h).2.2 j d (by simp [Ground.fieldAt])

private def RecordContext (a b : RecordTy Empty .producer) (c : CastTable)
    {p : Polarity} (t : Ty Empty p) : Prop :=
  match p,t with
  | .producer,_ => True
  | .demand,t => Accepts c (.record b) t → Accepts c (.record a) t

private theorem record_context {a b : RecordTy Empty .producer}
    (av : a.Valid) (order : FieldOrder a b) (c : CastTable) {p : Polarity} (t : Ty Empty p) :
    RecordContext a b c t := by
  have reject {q : Probe} (no : ¬ Probe.holdsAt c 0 (.record b : MonoTy) q)
      {req : Demand} (seen : Probe.holdsAt CastTable.empty 0 req q)
      (asked : Accepts c (.record b) req) : False :=
    no (asked.2.2 0 q seen)
  refine Ty.rec (motive_1 := fun _ t => RecordContext a b c t)
    (motive_2 := fun _ _ => True) (motive_3 := fun _ _ => True)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ t
  case refine_1 => intro pol k; cases k
  case refine_2 =>
    intro pol
    cases pol
    · trivial
    · exact fun h => (reject (q := .int) (fun u => u) (by simp [Probe.holdsAt,Probe.step]) h).elim
  case refine_3 =>
    intro pol
    cases pol
    · trivial
    · exact fun h => (reject (q := .bool) (fun u => u) (by simp [Probe.holdsAt,Probe.step]) h).elim
  case refine_4 =>
    intro pol
    cases pol
    · trivial
    · exact fun h => (reject (q := .unit) (fun u => u) (by simp [Probe.holdsAt,Probe.step]) h).elim
  case refine_5 =>
    intro pol
    cases pol
    · trivial
    · exact fun h => (reject (q := .int) (fun u => u) (by simp [Probe.holdsAt,Probe.step]) h).elim
  case refine_6 =>
    intro pol
    cases pol
    · trivial
    · exact fun _ => ⟨av,trivial,empty_any_mono c (.record a)⟩
  case refine_7 =>
    intro pol u v ihU ihV
    cases pol
    · trivial
    · exact fun h => (reject (q := .call .never .trivial) (fun u => u)
        (by simp [Probe.holdsAt,Probe.step]) h).elim
  case refine_8 => intros; trivial
  case refine_9 =>
    intro l r il ir h
    have left : Accepts c (.record b) l :=
      ⟨h.1,h.2.1.1,fun n q need => h.2.2 n q (Centers.inter_observes.mpr (.inl need))⟩
    have right : Accepts c (.record b) r :=
      ⟨h.1,h.2.1.2,fun n q need => h.2.2 n q (Centers.inter_observes.mpr (.inr need))⟩
    have gotl := il left
    have gotr := ir right
    exact ⟨gotl.1,h.2.1,fun n q need =>
      (Centers.inter_observes.mp need).elim (gotl.2.2 n q) (gotr.2.2 n q)⟩
  case refine_10 =>
    intro pol fields ih
    cases pol
    · trivial
    · intro h
      obtain ⟨_,valid,tests⟩ := (record_accepts_parts c b fields).mp h
      apply (record_accepts_parts c a fields).mpr
      refine ⟨av,valid,?_⟩
      intro j req atReq
      obtain ⟨value,atB,fit⟩ := tests j req atReq
      obtain ⟨actual,atA,below⟩ := order j value atB
      exact ⟨actual,atA,below.2.2 _ _ fit⟩
  case refine_11 =>
    intro pol g args ih
    cases pol
    · trivial
    · intro h
      by_cases ar : args.modes = []
      · have eq : args = .nil := by cases args <;> simp_all [TyArgs.modes]
        subst args
        exact (reject (q := .nominal g) (fun u => u) (by simp [Probe.holdsAt,Probe.step]) h).elim
      · have head := (Applied.appliedHead CastTable.empty 0 g g args args.modes).mpr ⟨ar,rfl,rfl⟩
        exact (reject (q := .applied g args.modes) (fun u => u) head h).elim
  all_goals intros; trivial

/-- Exact closed record subtype decomposition by visible fields. Duplicate
labels and invalid shadowed fields are treated by the original Spec. -/
theorem subtype_record_fields_iff (a b : RecordTy Empty .producer) :
    Subtype (.record a) (.record b) ↔ a.Valid ∧ b.Valid ∧ FieldOrder a b := by
  constructor
  · intro h
    refine ⟨h.1,h.2.1,?_⟩
    intro j target atB
    have valid := field_value_valid b j target h.2.1 atB
    have fits : Accepts CastTable.empty target .any :=
      ⟨valid,trivial,empty_any_mono CastTable.empty target⟩
    have silent := asks_one_field CastTable.empty b h.2.1 j target atB .any fits
    obtain ⟨actual,atA,ok⟩ := extract_one_field CastTable.empty a j .any (h.2.2 _ _ silent)
    refine ⟨actual,atA,ok.1,valid,?_⟩
    intro c test honors
    have sought := asks_one_field c b h.2.1 j target atB test honors
    obtain ⟨out,read,proved⟩ := extract_one_field c a j test (h.2.2 c _ sought)
    cases Option.some.inj (atA.symm.trans read)
    exact proved
  · rintro ⟨av,bv,order⟩
    exact ⟨av,bv,fun c test h => record_context av order c test h⟩

#print axioms subtype_record_fields_iff
end AppliedResiduation

namespace AppliedResiduation

private abbrev closed0 : Assignment 0 := Ground.anyAssignment 0

private structure QuotedType {p : Polarity} (t : Ty Empty p) where
  ann : AnnotationTy (Fin 0)
  read : (ann.toTy p).subst closed0 = t

private structure QuotedFields {p : Polarity} (t : RecordTy Empty p) where
  ann : List (Nat × AnnotationTy (Fin 0))
  read : fieldView closed0 p ann = t

private structure QuotedArgs {p : Polarity} (t : TyArgs Empty p) where
  ann : List (Variance × AnnotationTy (Fin 0))
  read : argView closed0 p ann = t

mutual
  /-- Discover a certificate, not the absence of one. In particular a
  failed quote of a join or a non-point nested interval is unknown. -/
  private def quoteType : {p : Polarity} → (t : Ty Empty p) → Option (QuotedType t)
    | _,.param name => nomatch name
    | _,.int => some ⟨.int,rfl⟩
    | _,.bool => some ⟨.bool,rfl⟩
    | _,.unit => some ⟨.unit,rfl⟩
    | _,.never => some ⟨.never,rfl⟩
    | _,.any => some ⟨.any,rfl⟩
    | p,.arrow a b => do
      let l ← quoteType a
      let r ← quoteType b
      pure ⟨.arrow l.ann r.ann,by
        change Ty.arrow ((l.ann.toTy p.flip).subst closed0) ((r.ann.toTy p).subst closed0) =
          Ty.arrow a b
        rw [l.read,r.read]⟩
    | _,.union .. => none
    | _,.inter .. => none
    | p,.record fs => do
      let f ← quoteFields fs
      pure ⟨.record f.ann,by
        change Ty.record (fieldView closed0 p f.ann) = Ty.record fs
        rw [f.read]⟩
    | p,.tycon f as => do
      let a ← quoteArgs as
      pure ⟨.applied f a.ann,by
        change Ty.tycon f (argView closed0 p a.ann) = Ty.tycon f as
        rw [a.read]⟩

  private def quoteFields : {p : Polarity} → (t : RecordTy Empty p) → Option (QuotedFields t)
    | _,.nil => some ⟨[],rfl⟩
    | p,.cons j a tail => do
      let h ← quoteType a
      let r ← quoteFields tail
      pure ⟨(j,h.ann)::r.ann,by
        change RecordTy.cons j ((h.ann.toTy p).subst closed0) (fieldView closed0 p r.ann) =
          .cons j a tail
        rw [h.read,r.read]⟩

  private def quoteArgs : {p : Polarity} → (t : TyArgs Empty p) → Option (QuotedArgs t)
    | _,.nil => some ⟨[],rfl⟩
    | p,.cov a tail => do
      let h ← quoteType a
      let r ← quoteArgs tail
      pure ⟨(.covariant,h.ann)::r.ann,by
        change TyArgs.cov ((h.ann.toTy p).subst closed0) (argView closed0 p r.ann) =
          .cov a tail
        rw [h.read,r.read]⟩
    | p,.contra a tail => do
      let h ← quoteType a
      let r ← quoteArgs tail
      pure ⟨(.contravariant,h.ann)::r.ann,by
        change TyArgs.contra ((h.ann.toTy p.flip).subst closed0) (argView closed0 p r.ann) =
          .contra a tail
        rw [h.read,r.read]⟩
    | p,.inv l u tail => do
      let h ← quoteType l
      let r ← quoteArgs tail
      if point : (h.ann.toTy .demand).subst closed0 = u then
        pure ⟨(.invariant,h.ann)::r.ann,by
          change TyArgs.inv ((h.ann.toTy .producer).subst closed0)
            ((h.ann.toTy .demand).subst closed0) (argView closed0 p r.ann) =
            .inv l u tail
          rw [h.read,point,r.read]⟩
      else none
    | p,.unused tail => do
      let r ← quoteArgs tail
      pure ⟨(.unused,.unit)::r.ann,by
        change TyArgs.unused (argView closed0 p r.ann) = .unused tail
        rw [r.read]⟩
end

private def mirrorProducer (t : MonoTy) : Option {d : Demand // Mirrored t d} := do
  let q ← quoteType t
  let ann := q.ann
  pure ⟨(ann.toTy .demand).subst closed0,by
    have m := annotation_mirrored closed0 (fun i => Fin.elim0 i) ann
    exact Eq.mp (congrArg (fun p => Mirrored p ((ann.toTy .demand).subst closed0)) q.read) m⟩

private def mirrorDemand (d : Demand) : Option {t : MonoTy // Mirrored t d} := do
  let q ← quoteType d
  let ann := q.ann
  pure ⟨(ann.toTy .producer).subst closed0,by
    have m := annotation_mirrored closed0 (fun i => Fin.elim0 i) ann
    exact Eq.mp (congrArg (fun p => Mirrored ((ann.toTy .producer).subst closed0) p) q.read) m⟩

/-- Discover separate mirrors of the specified visible slots. The two
endpoints of an invariant slot are quoted separately, so a valid non-point
interval is not collapsed to a point. -/
def discoverAnchors : (b : TyArgs Empty .producer) → Option (AnchoredSpine b)
  | .nil => some .nil
  | .cov b tail => do
    let h ← mirrorProducer b
    let r ← discoverAnchors tail
    pure (.cov h.val h.property r)
  | .contra b tail => do
    let h ← mirrorDemand b
    let r ← discoverAnchors tail
    pure (.contra h.val h.property r)
  | .inv l u tail => do
    let h ← mirrorProducer l
    let k ← mirrorDemand u
    let r ← discoverAnchors tail
    pure (.inv h.val k.val h.property k.property r)
  | .unused tail => do
    let r ← discoverAnchors tail
    pure (.unused r)

/-- An actual closed decision, with an explicit unknown outside its
certificate fragment. A positive or negative answer is exact. -/
def decideApplied? (f : Nat) (b : TyArgs Empty .producer) (a : MonoTy) : Option Bool :=
  if b.modes = [] then none else (discoverAnchors b).map (fun cert => checkAnchoredApplied f cert a)

theorem decideApplied_answer_iff (f : Nat) (b : TyArgs Empty .producer) (a : MonoTy)
    (answer : Bool) (out : decideApplied? f b a = some answer) :
    answer = true ↔ Subtype a (.tycon f b) := by
  unfold decideApplied? at out
  by_cases ar : b.modes = []
  · simp [ar] at out
  · rw [ite_eq_right ar] at out
    obtain ⟨cert,_,rfl⟩ := Option.map_eq_some_iff.mp out
    exact checkAnchoredApplied_iff f cert ar a

#print axioms decideApplied_answer_iff
end AppliedResiduation

namespace AppliedResiduation

private def decideMirror? (a b : MonoTy) : Option Bool :=
  (mirrorProducer b).map fun test => Ground.accepts a test.val

private theorem decideMirror_answer_iff (a b : MonoTy) (answer : Bool)
    (found : decideMirror? a b = some answer) :
    answer = true ↔ Subtype a b := by
  obtain ⟨test,_,rfl⟩ := Option.map_eq_some_iff.mp found
  exact (Ground.mirrored_subtype_iff a b test.val test.property).symm

/-- Compare closed producers where an exact certificate is available.
Reflexivity needs validity, not a mirror. An applied head uses endpoint
certificates independently; other shapes try an annotation mirror.
An unanswered comparison is not a negative answer. -/
private def decideLeafSubtype? (a b : MonoTy) : Option Bool :=
  if a = b then some (Ground.validTy a) else
    match b with
    | .tycon f slots =>
      match decideApplied? f slots a with
      | some answer => some answer
      | none => decideMirror? a b
    | _ => decideMirror? a b

private theorem decideLeafSubtype_answer_iff (a b : MonoTy) (answer : Bool)
    (found : decideLeafSubtype? a b = some answer) :
    answer = true ↔ Subtype a b := by
  unfold decideLeafSubtype? at found
  by_cases eq : a = b
  · rw [ite_eq_left eq] at found
    cases Option.some.inj found
    subst b
    exact (Ground.valid_iff a).trans ⟨fun valid => ⟨valid,valid,fun _ _ proof => proof⟩,fun h => h.1⟩
  · rw [ite_eq_right eq] at found
    cases b
    all_goals try exact decideMirror_answer_iff _ _ _ found
    case tycon f slots =>
      cases read : decideApplied? f slots a with
      | none => exact decideMirror_answer_iff _ _ _ (by simpa only [read] using found)
      | some yes =>
        have same : yes = answer := Option.some.inj (by simpa only [read] using found)
        subst answer
        exact decideApplied_answer_iff _ _ _ _ read

private def AnswerExact (r : Option Bool) (P : Prop) : Prop :=
  ∀ v, r = some v → (v = true ↔ P)

end AppliedResiduation

namespace AppliedResiduation

/-- A proof-producing partial decision. Erasure leaves a three-way runtime
result; lack of a witness is distinct from an actual counterproof. -/
private inductive Partial (P : Prop) where
  | yes : P → Partial P
  | no : (¬ P) → Partial P
  | unknown : Partial P

private def Partial.answer {P : Prop} : Partial P → Option Bool
  | .yes _ => some true
  | .no _ => some false
  | .unknown => none

private theorem Partial.answer_exact {P : Prop} (d : Partial P) : AnswerExact d.answer P := by
  intro b found
  cases d with
  | yes proof => cases Option.some.inj found; exact ⟨fun _ => proof,fun _ => rfl⟩
  | no refute =>
    cases Option.some.inj found
    exact ⟨fun h => False.elim (Bool.false_ne_true h),fun h => False.elim (refute h)⟩
  | unknown => cases found

private def Partial.ofAnswer {P : Prop} (result : Option Bool) (exactly : AnswerExact result P) :
    Partial P :=
  match result with
  | some true => .yes ((exactly true rfl).mp rfl)
  | some false => .no fun proof => Bool.false_ne_true ((exactly false rfl).mpr proof)
  | none => .unknown

private def Partial.ofBool {P : Prop} (b : Bool) (exactly : b = true ↔ P) : Partial P :=
  Partial.ofAnswer (some b) (fun _ found => Option.some.inj found ▸ exactly)

private def Partial.cast {P Q : Prop} (d : Partial P) (eq : P ↔ Q) : Partial Q :=
  match d with
  | .yes proof => .yes (eq.mp proof)
  | .no refute => .no (fun proof => refute (eq.mpr proof))
  | .unknown => .unknown

private def Partial.and {P Q : Prop} (p : Partial P) (q : Unit → Partial Q) : Partial (P ∧ Q) :=
  match p with
  | .no refuse => .no (fun h => refuse h.1)
  | .yes witness =>
    match q () with
    | .yes proof => .yes ⟨witness,proof⟩
    | .no refuse => .no (fun h => refuse h.2)
    | .unknown => .unknown
  | .unknown =>
    match q () with
    | .no refuse => .no (fun h => refuse h.2)
    | _ => .unknown

private def Partial.all {α : Type} {P : α → Prop}
    (f : ∀ a, Partial (P a)) : (xs : List α) → Partial (∀ a ∈ xs, P a)
  | [] => .yes (by simp)
  | x::xs => ((f x).and fun _ => Partial.all f xs).cast (by
      constructor
      · rintro ⟨one,rest⟩ a whenIn
        exact (List.mem_cons.mp whenIn).elim (fun h => h.symm ▸ one) (rest a)
      · exact fun h => ⟨h x (.head _),fun a ha => h a (.tail _ ha)⟩)

private def validDecision {p : Polarity} (a : Ty Empty p) : Partial a.Valid :=
  .ofBool (Ground.validTy a) (Ground.valid_iff a)

/-- The positive join on the left produces two independent lower
endpoint obligations, each with its own quantification over probes. -/
theorem lower_union_left_iff (a b t : MonoTy) :
    LowerOrder (.union a b) t ↔ LowerOrder a t ∧ LowerOrder b t := by
  constructor
  · intro h
    exact ⟨fun d ok honor c n q need => (Centers.union_observes.mp (h d ok honor c n q need)).1,
      fun d ok honor c n q need => (Centers.union_observes.mp (h d ok honor c n q need)).2⟩
  · rintro ⟨first,second⟩ d ok honor c n q need
    exact Centers.union_observes.mpr ⟨first d ok honor c n q need,second d ok honor c n q need⟩

/-- The upper endpoint orders both components of a negative intersection.
This does not replace either component by a producer subtype test. -/
theorem upper_inter_left_iff (a b t : Demand) :
    UpperOrder (.inter a b) t ↔ UpperOrder a t ∧ UpperOrder b t := by
  constructor
  · intro h
    exact ⟨fun u ok honor c n q need => h u ok honor c n q (Centers.inter_observes.mpr (.inl need)),
      fun u ok honor c n q need => h u ok honor c n q (Centers.inter_observes.mpr (.inr need))⟩
  · rintro ⟨first,second⟩ u ok honor c n q need
    exact (Centers.inter_observes.mp need).elim (first u ok honor c n q) (second u ok honor c n q)

/-- The same negative intersection splits at caller probes, with the
ambient cast table and the caller depth both held fixed. -/
theorem contra_inter_left_iff (a b t : Demand) :
    ContraOrder (.inter a b) t ↔ ContraOrder a t ∧ ContraOrder b t := by
  constructor
  · intro h
    exact ⟨fun c u ok honor n v fits q need =>
      h c u ok honor n v fits q (Centers.inter_observes.mpr (.inl need)),
      fun c u ok honor n v fits q need =>
      h c u ok honor n v fits q (Centers.inter_observes.mpr (.inr need))⟩
  · rintro ⟨first,second⟩ c u ok honor n v fits q need
    exact (Centers.inter_observes.mp need).elim (first c u ok honor n v fits q)
      (second c u ok honor n v fits q)

private def contraDecision (a b : Demand) : Partial (ContraOrder a b) :=
  if same : a = b then .yes (by subst b; exact fun _ _ _ h => h)
  else match mirrorDemand b with
    | some c => .ofBool (Ground.guarantees c.val a) (contra_mirror_iff a b c.val c.property).symm
    | none =>
      match a with
      | .any => .yes (fun c _ _ _ n value _ => empty_any_mono c value n)
      | .inter l r =>
        ((contraDecision l b).and fun _ => contraDecision r b).cast (contra_inter_left_iff l r b).symm
      | _ => .unknown
termination_by sizeOf a

private def lowerDecision (a b : MonoTy) : Partial (LowerOrder a b) :=
  if same : a = b then .yes (by subst b; exact fun _ _ h => h)
  else match mirrorProducer b with
    | some c => .ofBool (Ground.guarantees a c.val) (lower_mirror_iff a b c.val c.property).symm
    | none =>
      match a with
      | .never => .yes (fun test _ _ c => Ground.type_never c test)
      | .union l r =>
        ((lowerDecision l b).and fun _ => lowerDecision r b).cast (lower_union_left_iff l r b).symm
      | _ => .unknown
termination_by sizeOf a

private def upperDecision (a b : Demand) : Partial (UpperOrder a b) :=
  if same : a = b then .yes (by subst b; exact fun _ _ h => h)
  else match mirrorDemand b with
    | some c => .ofBool (Ground.guarantees c.val a) (upper_mirror_iff a b c.val c.property).symm
    | none =>
      match a with
      | .any => .yes (fun test _ _ c => Ground.type_any c test)
      | .inter l r =>
        ((upperDecision l b).and fun _ => upperDecision r b).cast (upper_inter_left_iff l r b).symm
      | _ => .unknown
termination_by sizeOf a

#print axioms lower_union_left_iff
#print axioms upper_inter_left_iff
#print axioms contra_inter_left_iff

private def subtypeNeverDecision (b : MonoTy) : Partial (Subtype .never b) :=
  (validDecision b).cast ⟨never_subtype b,fun h => h.2.1⟩

private theorem subtype_any_iff (a : MonoTy) : Subtype a .any ↔ a.Valid := by
  constructor
  · exact fun h => h.1
  · intro v
    refine ⟨v,trivial,?_⟩
    intro c req pass
    refine ⟨v,pass.2.1,?_⟩
    intro n q want
    have fromTop := pass.2.2 n q want
    cases n <;> cases q <;> simp [Probe.holdsAt,Probe.step] at fromTop ⊢
    all_goals exact (False.elim fromTop)


private def partialSpine (go : ∀ a b, Partial (Subtype a b)) :
    (a b : TyArgs Empty .producer) → Partial (SpineOrder a b)
  | .nil,.nil => .yes .nil
  | .cov a as,.cov b bs =>
    ((go a b).and fun _ => partialSpine go as bs).cast
      ⟨fun h => .cov h.1 h.2,fun h => by cases h; exact ⟨‹Subtype _ _›,‹SpineOrder _ _›⟩⟩
  | .contra a as,.contra b bs =>
    ((contraDecision a b).and fun _ => partialSpine go as bs).cast
      ⟨fun h => .contra h.1 h.2,fun h => by cases h; exact ⟨‹ContraOrder _ _›,‹SpineOrder _ _›⟩⟩
  | .inv l h as,.inv r k bs =>
    ((lowerDecision l r).and fun _ =>
      (upperDecision h k).and fun _ => partialSpine go as bs).cast
      ⟨fun h => .inv h.1 h.2.1 h.2.2,fun h => by
        cases h
        exact ⟨‹LowerOrder _ _›,‹UpperOrder _ _›,‹SpineOrder _ _›⟩⟩
  | .unused as,.unused bs =>
    (partialSpine go as bs).cast ⟨SpineOrder.unused,fun h => by cases h; assumption⟩
  | .nil,.cov ..
  | .nil,.contra ..
  | .nil,.inv ..
  | .nil,.unused .. => .no (fun no => by cases no)
  | .cov ..,.nil
  | .cov ..,.contra ..
  | .cov ..,.inv ..
  | .cov ..,.unused .. => .no (fun no => by cases no)
  | .contra ..,.nil
  | .contra ..,.cov ..
  | .contra ..,.inv ..
  | .contra ..,.unused .. => .no (fun no => by cases no)
  | .inv ..,.nil
  | .inv ..,.cov ..
  | .inv ..,.contra ..
  | .inv ..,.unused .. => .no (fun no => by cases no)
  | .unused ..,.nil
  | .unused ..,.cov ..
  | .unused ..,.contra ..
  | .unused ..,.inv .. => .no (fun no => by cases no)
termination_by a _ => sizeOf a

private def partialApplied (go : ∀ a b, Partial (Subtype a b)) (family : Nat)
    (a : MonoTy) (b : TyArgs Empty .producer) (nonempty : b.modes ≠ []) :
    Partial (Subtype a (.tycon family b)) :=
  if valid : Ground.validArgs b = true then
    let bv := (validArgs_exact b).mp valid
    match found : collectApplied family b.modes a with
    | none => .no (fun h => by
      obtain ⟨parts,existsParts,_⟩ := (subtype_to_applied_collect_iff family b bv nonempty a).mp h
      rw [found] at existsParts
      contradiction)
    | some parts =>
      (Partial.all (fun t =>
        (Partial.ofBool (Ground.validArgs t) (validArgs_exact t)).and
          (fun _ => partialSpine go t b)) parts).cast
        ((Iff.intro (fun yes => ⟨parts,found,yes⟩) (fun h => by
          obtain ⟨ps,read,property⟩ := h
          cases Option.some.inj (found.symm.trans read)
          exact property)).trans (subtype_to_applied_collect_iff family b bv nonempty a).symm)
  else .no (fun h => valid ((validArgs_exact b).mpr h.2.1))

private def fieldComparison (go : ∀ a b, Partial (Subtype a b))
    (a b : RecordTy Empty .producer) (j : Nat) :
    Partial (∀ t, Ground.fieldAt b j = some t →
      ∃ u, Ground.fieldAt a j = some u ∧ Subtype u t) :=
  match found : Ground.fieldAt b j with
  | none => .yes (by intro t h; contradiction)
  | some t =>
    match value : Ground.fieldAt a j with
    | none => .no (by
      intro yes
      obtain ⟨_,read,_⟩ := yes t rfl
      cases read)
    | some u =>
      (go u t).cast ⟨fun sub v read => by
        cases Option.some.inj read
        exact ⟨u,rfl,sub⟩,
        fun h => by
          obtain ⟨v,read,sub⟩ := h t rfl
          cases Option.some.inj read
          exact sub⟩

private def partialRecord (go : ∀ a b, Partial (Subtype a b))
    (a b : RecordTy Empty .producer) : Partial (Subtype (.record a) (.record b)) :=
  ((validDecision (.record a)).and fun _ =>
    (validDecision (.record b)).and fun _ =>
      Partial.all (fieldComparison go a b) (Ground.labels b).eraseDups).cast
    ((Iff.intro
      (fun h => ⟨h.1,h.2.1,fun j t found => h.2.2 j (List.mem_eraseDups.mpr (Ground.found_info b j t found).1) t found⟩)
      (fun h => ⟨h.1,h.2.1,fun j _ => h.2.2 j⟩)).trans (subtype_record_fields_iff a b).symm)


private def partialArrow (go : ∀ a b, Partial (Subtype a b))
    (a c : Demand) (b d : MonoTy) :
    Partial (Subtype (.arrow a b) (.arrow c d)) :=
  ((validDecision a).and fun _ =>
    (validDecision c).and fun _ =>
      (contraDecision a c).and fun _ => go b d).cast
    (subtype_arrow_slots_iff a c b d).symm

private def leafDecision (a b : MonoTy) : Partial (Subtype a b) :=
  Partial.ofAnswer (decideLeafSubtype? a b) (decideLeafSubtype_answer_iff a b)

/-- One admitted target branch suffices. Two rejected individual branches
do not refute the comparison to their union. -/
private def partialUnionTarget (go : ∀ a b, Partial (Subtype a b))
    (a l r : MonoTy) : Partial (Subtype a (.union l r)) :=
  match validDecision (.union l r : MonoTy) with
  | .no bad => .no (fun h => bad h.2.1)
  | .unknown => .unknown
  | .yes valid =>
    match go a l with
    | .yes h => .yes (subTrans h (DeferredCase.left_below_join l r valid.1 valid.2))
    | _ =>
      match go a r with
      | .yes h => .yes (subTrans h (DeferredCase.right_below_join l r valid.1 valid.2))
      | _ => .unknown

private def composeSubtype : Nat → (a b : MonoTy) → Partial (Subtype a b)
  | 0,a,b => leafDecision a b
  | n+1,a,b =>
    match leafDecision a b with
    | .unknown =>
      match a,b with
      | .never,b => subtypeNeverDecision b
      | a,.any => (validDecision a).cast (subtype_any_iff a).symm
      | .union u v,b =>
        ((composeSubtype n u b).and fun _ => composeSubtype n v b).cast
          (DeferredCase.subtype_union_iff u v b).symm
      | a,.union l r => partialUnionTarget (composeSubtype n) a l r
      | .arrow a b,.arrow c d => partialArrow (composeSubtype n) a c b d
      | .record a,.record b => partialRecord (composeSubtype n) a b
      | a,.tycon family args =>
        if arity : args.modes ≠ [] then
          partialApplied (composeSubtype n) family a args arity
        else .unknown
      | _,_ => .unknown
    | answer => answer

/-- A recursive closed comparator. Producer unions recurse on all source
arms; function results, visible record fields and covariant arguments
recurse on their true subtype obligations. The recursion budget is
derived from the two finite type trees, not from examples or head counts. -/
def decideClosedSubtype? (a b : MonoTy) : Option Bool :=
  (composeSubtype (Ground.nodes a + Ground.nodes b + 1) a b).answer

theorem decideClosedSubtype_answer_iff (a b : MonoTy)
    (answer : Bool) (found : decideClosedSubtype? a b = some answer) :
    answer = true ↔ Subtype a b :=
  (composeSubtype (Ground.nodes a + Ground.nodes b + 1) a b).answer_exact answer found

#print axioms decideClosedSubtype_answer_iff
end AppliedResiduation

namespace AppliedResiduation

/-- This certifies a row at an already supplied closed assignment. It is
not a search for, or a refutation of, coherent assignments. -/
def checkClosedRow? {n : Nat} (x : Assignment n) (r : Bound (Fin n)) : Option Bool :=
  match r with
  | .subtype a b => decideClosedSubtype? (a.subst x) (b.subst x)
  | .accepts .. | .within .. => some (Ground.checkRow x r)

theorem checkClosedRow_answer_iff {n : Nat} (x : Assignment n) (r : Bound (Fin n))
    (answer : Bool) (found : checkClosedRow? x r = some answer) :
    answer = true ↔ Centers.Holds x r := by
  cases r with
  | subtype a b => exact decideClosedSubtype_answer_iff (a.subst x) (b.subst x) answer found
  | accepts a d =>
    cases Option.some.inj found
    exact Ground.supported_check_iff x (.accepts a d) trivial
  | within j lo hi =>
    cases Option.some.inj found
    exact Ground.supported_check_iff x (.within j lo hi) trivial

#print axioms decideClosedSubtype_answer_iff
#print axioms checkClosedRow_answer_iff
end AppliedResiduation

namespace AppliedResiduation

private def meetAnswers : Option Bool → Option Bool → Option Bool
  | some false,_ => some false
  | _,some false => some false
  | some true,some true => some true
  | _,_ => none

private theorem meet_exact {P Q : Prop} (a b : Option Bool)
    (left : AnswerExact a P) (right : AnswerExact b Q) :
    AnswerExact (meetAnswers a b) (P ∧ Q) := by
  intro v h
  cases a with
  | none =>
    cases b with
    | none => cases h
    | some b =>
      cases b with
      | false =>
        cases Option.some.inj h
        have q : ¬ Q := fun h => Bool.false_ne_true ((right false rfl).mpr h)
        simp [q]
      | true => cases h
  | some a =>
    cases a with
    | false =>
      cases Option.some.inj h
      have p : ¬ P := fun h => Bool.false_ne_true ((left false rfl).mpr h)
      simp [p]
    | true =>
      cases b with
      | none => cases h
      | some b =>
        cases b with
        | false =>
          cases Option.some.inj h
          have q : ¬ Q := fun h => Bool.false_ne_true ((right false rfl).mpr h)
          simp [q]
        | true =>
          cases Option.some.inj h
          exact ⟨fun _ => ⟨(left true rfl).mp rfl,(right true rfl).mp rfl⟩,fun _ => rfl⟩

private def checkClosedRows? {n : Nat} (x : Assignment n) : List (Bound (Fin n)) → Option Bool
  | [] => some true
  | r::rs => meetAnswers (checkClosedRow? x r) (checkClosedRows? x rs)

private theorem checkClosedRows_exact {n : Nat} (x : Assignment n) (rs : List (Bound (Fin n))) :
    AnswerExact (checkClosedRows? x rs) (∀ r ∈ rs, Centers.Holds x r) := by
  induction rs with
  | nil =>
    intro b h
    cases Option.some.inj h
    simp
  | cons r rs ih =>
    intro b h
    exact (meet_exact _ _ (checkClosedRow_answer_iff x r) ih b h).trans
      ⟨fun ⟨left,right⟩ u hit =>
        (List.mem_cons.mp hit).elim (fun same => same.symm ▸ left) (fun more => right u more),
       fun all => ⟨all _ (.head _),fun u h => all u (.tail _ h)⟩⟩

/-- A certifying checker for a supplied closed assignment. A negative
answer is about this assignment, not the existence of a different one. -/
def checkClosedWitness? (s : Scheme) (x : Assignment s.parameters) : Option Bool :=
  meetAnswers (some (Ground.validTy (s.body.subst x))) (checkClosedRows? x s.bounds)

theorem checkClosedWitness_answer_iff (s : Scheme) (x : Assignment s.parameters)
    (v : Bool) (found : checkClosedWitness? s x = some v) :
    v = true ↔ (s.body.subst x).Valid ∧ ∀ r ∈ s.bounds, Centers.Holds x r := by
  have body : AnswerExact (some (Ground.validTy (s.body.subst x))) (s.body.subst x).Valid := by
    intro b h
    cases Option.some.inj h
    exact Ground.valid_iff _
  exact meet_exact _ _ body (checkClosedRows_exact x s.bounds) v found

theorem checkClosedWitness_instance (s : Scheme) (x : Assignment s.parameters)
    (c : Coherent x) (found : checkClosedWitness? s x = some true) :
    s.Instance (s.body.subst x) := by
  obtain ⟨valid,rows⟩ := (checkClosedWitness_answer_iff s x true found).mp rfl
  refine ⟨valid,x,c,?_,rfl⟩
  intro row hit
  cases row <;> exact rows _ hit

#print axioms checkClosedWitness_answer_iff
#print axioms checkClosedWitness_instance
end AppliedResiduation



namespace AppliedResiduation

private abbrev ClosedAnnotation := AnnotationTy (Fin 0)

private def choices : (n : Nat) →
    (Fin n → List ClosedAnnotation) → List (Fin n → ClosedAnnotation)
  | 0,_ => [fun i => Fin.elim0 i]
  | n+1,palette =>
    (palette 0).flatMap fun a =>
      (choices n (fun i => palette i.succ)).map (fun f => Fin.cases a f)

private theorem choices_mem (n : Nat) (palette : Fin n → List ClosedAnnotation)
    (f : Fin n → ClosedAnnotation) : f ∈ choices n palette ↔ ∀ i, f i ∈ palette i := by
  induction n with
  | zero =>
    constructor
    · intro _ i
      exact Fin.elim0 i
    · intro _
      apply List.mem_singleton.mpr
      funext i
      exact Fin.elim0 i
  | succ n ih =>
    rw [choices]
    constructor
    · intro member
      obtain ⟨a,first,h⟩ := List.mem_flatMap.mp member
      obtain ⟨g,tail,eq⟩ := List.mem_map.mp h
      subst f
      intro i
      refine Fin.cases first (fun j => ?_) i
      exact (ih _ _).mp tail j
    · intro all
      apply List.mem_flatMap.mpr
      refine ⟨f 0,all 0,List.mem_map.mpr ⟨fun j => f j.succ,?_ ,?_⟩⟩
      · exact (ih _ _).mpr (fun j => all j.succ)
      · funext j
        exact Fin.cases rfl (fun _ => rfl) j

private inductive FiniteAnswer {α : Type} (P : α → Prop) : List α → Type
  | hit {domain} (a : α) : a ∈ domain → P a → FiniteAnswer P domain
  | exhausted {domain} : (¬ ∃ a ∈ domain, P a) → FiniteAnswer P domain
  | unknown {domain} : FiniteAnswer P domain

private def findFinite {α : Type} {P : α → Prop} (test : ∀ a, Partial (P a)) :
    (domain : List α) → FiniteAnswer P domain
  | [] => .exhausted (by rintro ⟨_,h,_⟩; cases h)
  | a::rest =>
    match test a with
    | .yes h => .hit a (.head _) h
    | .no absent =>
      match findFinite test rest with
      | .hit b member h => .hit b (.tail _ member) h
      | .exhausted refute =>
        .exhausted (fun ⟨b,member,good⟩ =>
          (List.mem_cons.mp member).elim (fun eq => absent (eq ▸ good))
            (fun still => refute ⟨b,still,good⟩))
      | .unknown => .unknown
    | .unknown =>
      match findFinite test rest with
      | .hit b member h => .hit b (.tail _ member) h
      | .exhausted _ | .unknown => .unknown

/-- Compile an annotation choice once per name, sharing the same two
polar views across every relevant row and across the result body. -/
def paletteAssignment {n : Nat} (f : Fin n → ClosedAnnotation) : Assignment n :=
  Ground.cachedAssignment f

theorem paletteAssignment_coherent {n : Nat} (f : Fin n → ClosedAnnotation) :
    Coherent (paletteAssignment f) := Ground.cached_coherent f

/-- This is feasibility of one specified assignment, not of a type that
might also have an unrelated instantiation. -/
def FeasibleAt (s : Scheme) (x : Assignment s.parameters) : Prop :=
  (s.body.subst x).Valid ∧ ∀ r ∈ s.bounds, Centers.Holds x r

private def checkFeasibility (s : Scheme) (x : Assignment s.parameters) : Partial (FeasibleAt s x) :=
  Partial.ofAnswer (checkClosedWitness? s x) (checkClosedWitness_answer_iff s x)

theorem feasibleInstance (s : Scheme) (x : Assignment s.parameters)
    (consistent : Coherent x) (holds : FeasibleAt s x) : s.Instance (s.body.subst x) := by
  refine ⟨holds.1,x,consistent,?_,rfl⟩
  intro r requested
  cases r <;> exact holds.2 _ requested

/-- Exhaustion is relative to the specified finite annotation choices for
each name. A candidate with an unanswered row cannot refute the palette. -/
inductive PaletteAnswer (s : Scheme) (palette : Fin s.parameters → List ClosedAnnotation) where
  | found (f : Fin s.parameters → ClosedAnnotation) :
      (∀ i, f i ∈ palette i) → FeasibleAt s (paletteAssignment f) → PaletteAnswer s palette
  | excluded :
      (¬ ∃ f : Fin s.parameters → ClosedAnnotation,
        (∀ i, f i ∈ palette i) ∧ FeasibleAt s (paletteAssignment f)) → PaletteAnswer s palette
  | unknown : PaletteAnswer s palette

def solvePalette (s : Scheme) (palette : Fin s.parameters → List ClosedAnnotation) :
    PaletteAnswer s palette :=
  let entries := choices s.parameters palette
  match findFinite (fun f => checkFeasibility s (paletteAssignment f)) entries with
  | .hit f member proof => .found f ((choices_mem s.parameters palette f).mp member) proof
  | .exhausted refute => .excluded (fun ⟨f,member,proof⟩ =>
      refute ⟨f,(choices_mem s.parameters palette f).mpr member,proof⟩)
  | .unknown => .unknown

theorem paletteWitnessInstance (s : Scheme) (f : Fin s.parameters → ClosedAnnotation)
    (proof : FeasibleAt s (paletteAssignment f)) :
    s.Instance (s.body.subst (paletteAssignment f)) :=
  feasibleInstance s _ (paletteAssignment_coherent f) proof

/-- On a parameter-free packet, palette exclusion is global: every
closed assignment is the unique one on the empty name set. -/
theorem zeroPalette_iff (s : Scheme) (zero : s.parameters = 0)
    (palette : Fin s.parameters → List ClosedAnnotation) :
    (∃ f : Fin s.parameters → ClosedAnnotation,
      (∀ i, f i ∈ palette i) ∧ FeasibleAt s (paletteAssignment f)) ↔ ∃ t, s.Instance t := by
  constructor
  · rintro ⟨f,_,h⟩
    exact ⟨_,paletteWitnessInstance s f h⟩
  · rintro ⟨t,valid,x,_,rows,body⟩
    let f : Fin s.parameters → ClosedAnnotation := fun i => Fin.elim0 (i.cast zero)
    have same : paletteAssignment f = x := by
      funext pol i
      exact Fin.elim0 (i.cast zero)
    refine ⟨f,fun i => Fin.elim0 (i.cast zero),?_⟩
    rw [same]
    refine ⟨body.symm ▸ valid,?_⟩
    intro r member
    cases r <;> exact rows _ member

#print axioms paletteAssignment_coherent
#print axioms feasibleInstance
#print axioms solvePalette
#print axioms paletteWitnessInstance
#print axioms zeroPalette_iff

/-- Replace a coherent assignment by a coherent observationally equal one,
keeping all original bounds, not only the bounds used to select a point. -/
theorem feasibleUnderSameObservations (s : Scheme) (x y : Assignment s.parameters)
    (coherent : Coherent y)
    (same : ∀ p i, DeferredCase.SameObservations (x p i) (y p i))
    (h : FeasibleAt s x) : FeasibleAt s y := by
  have preserves {p : Polarity} (a : Ty (Fin s.parameters) p) :
      (a.subst x).Valid → (a.subst y).Valid :=
    substituted_valid_if_same_observations x y coherent same a
  have observes {p : Polarity} (a : Ty (Fin s.parameters) p) :=
    DeferredCase.subst_preserves_observation_agreement x y same a
  refine ⟨preserves s.body h.1,?_⟩
  intro row member
  have old := h.2 row member
  cases row with
  | subtype a b =>
    change Subtype (a.subst x) (b.subst x) at old
    refine ⟨preserves a old.1,preserves b old.2.1,?_⟩
    intro t d fits
    have oldFit : Accepts t (b.subst x) d :=
      ⟨old.2.1,fits.2.1,fun n q need => (observes b t n q).mpr (fits.2.2 n q need)⟩
    exact ⟨preserves a old.1,fits.2.1,fun n q need =>
      (observes a t n q).mp ((old.2.2 t d oldFit).2.2 n q need)⟩
  | accepts a d =>
    change Accepts CastTable.empty (a.subst x) (d.subst x) at old
    exact ⟨preserves a old.1,preserves d old.2.1,fun n q need =>
      (observes a _ n q).mp (old.2.2 n q ((observes d _ n q).mpr need))⟩
  | within j l u =>
    change x.Within j (l.subst x) (u.subst x) at old
    refine ⟨preserves l old.1,preserves u old.2.1,?_⟩
    intro t
    obtain ⟨lo,point,hi⟩ := old.2.2 t
    exact ⟨fun n q need => (observes l t n q).mp (lo n q ((same .demand j t n q).mpr need)),
      fun n q need => (same .producer j t n q).mp (point n q ((same .demand j t n q).mpr need)),
      fun n q need => (same .producer j t n q).mp (hi n q ((observes u t n q).mpr need))⟩

/-- Actual simultaneous positions in a pair of written argument
spines. Only aligned slots are traversed, and the matched invariant
uses both views of the very same formal variable. -/
private inductive PinAt {n : Nat} (i : Fin n) (a : ClosedAnnotation) :
    TyArgs (Fin n) .producer → TyArgs (Fin n) .producer → Prop
  | here (as bs) : PinAt i a
      (.inv (reopenGround (positive closed0 a)) (reopenGround (negative closed0 a)) as)
      (.inv (.param i) (.param i) bs)
  | cov {as bs} (l r) : PinAt i a as bs → PinAt i a (.cov l as) (.cov r bs)
  | contra {as bs} (l r) : PinAt i a as bs → PinAt i a (.contra l as) (.contra r bs)
  | inv {as bs} (l u r v) : PinAt i a as bs → PinAt i a (.inv l u as) (.inv r v bs)
  | unused {as bs} : PinAt i a as bs → PinAt i a (.unused as) (.unused bs)

private theorem pin_at_constraints {n : Nat} (x : Assignment n) (i : Fin n) (a : ClosedAnnotation)
    {as bs : TyArgs (Fin n) .producer} (pos : PinAt i a as bs)
    (order : SpineOrder (as.subst x) (bs.subst x)) (valid : (bs.subst x).Valid) :
    LowerOrder (positive closed0 a) (x .producer i) ∧
      UpperOrder (negative closed0 a) (x .demand i) ∧
      (∀ t, Guarantees t (x .producer i) (x .demand i)) := by
  induction pos with
  | here as bs =>
    have check : SpineOrder
      (.inv (positive closed0 a) (negative closed0 a) (as.subst x))
      (.inv (x .producer i) (x .demand i) (bs.subst x)) := by
      simpa only [TyArgs.subst,Ty.subst,reopenGround_subst] using order
    cases check with
    | inv lower upper tail => exact ⟨lower,upper,valid.2.2.1⟩
  | cov l r more ih =>
    simp only [TyArgs.subst] at order
    cases order with
    | cov head tail => exact ih tail valid.2
  | contra l r more ih =>
    simp only [TyArgs.subst] at order
    cases order with
    | contra head tail => exact ih tail valid.2
  | inv l u r v more ih =>
    simp only [TyArgs.subst] at order
    cases order with
    | inv lower upper tail => exact ih tail valid.2.2.2
  | unused more ih =>
    simp only [TyArgs.subst] at order
    cases order with
    | unused tail => exact ih tail valid

/-- Membership of an actual same-family Subtype row with a point-invariant
slot pins one scheme parameter. Other slots are kept in the original row. -/
private def HasSubtypePin (s : Scheme) (i : Fin s.parameters) (a : ClosedAnnotation) : Prop :=
  ∃ family as bs,
    Bound.subtype (.tycon family as) (.tycon family bs) ∈ s.bounds ∧ PinAt i a as bs

private theorem endpointTestsObservations {n : Nat} (x : Assignment n) (coherent : Coherent x)
    (i : Fin n) (a : ClosedAnnotation)
    (lo : ∀ t, Guarantees t (positive closed0 a) (x .demand i))
    (hi : ∀ t, Guarantees t (x .producer i) (negative closed0 a)) :
    ∀ p, DeferredCase.SameObservations (x p i) (paletteAssignment (fun _ : Fin n => a) p i) := by
  have point := Ground.closed_annotation_mirrored a
  have pack := Ground.cached_views (fun _ : Fin n => a) i
  intro p t n q
  cases p with
  | producer =>
    change Probe.holdsAt t n (x .producer i) q ↔
      Probe.holdsAt t n (Ground.cachedAssignment (fun _ => a) .producer i) q
    rw [pack.1]
    exact ⟨fun h => lo t n q ((coherent i).2.2 t n q h),
      fun h => hi t n q ((point.2.2 t n q).mp h)⟩
  | demand =>
    change Probe.holdsAt t n (x .demand i) q ↔
      Probe.holdsAt t n (Ground.cachedAssignment (fun _ => a) .demand i) q
    rw [pack.2]
    exact ⟨fun h => (point.2.2 t n q).mp (lo t n q h),
      fun h => (coherent i).2.2 t n q (hi t n q h)⟩

private theorem subtypePinObservations (s : Scheme)
    (x : Assignment s.parameters) (coherent : Coherent x) (holds : FeasibleAt s x)
    (i : Fin s.parameters) (a : ClosedAnnotation) (pinned : HasSubtypePin s i a) :
    ∀ p, DeferredCase.SameObservations (x p i) (paletteAssignment (fun _ : Fin s.parameters => a) p i) := by
  obtain ⟨family,as,bs,member,pin⟩ := pinned
  have actual := holds.2 _ member
  change Subtype (.tycon family (as.subst x)) (.tycon family (bs.subst x)) at actual
  have arity : (bs.subst x).modes ≠ [] := by
    cases pin <;> simp [TyArgs.subst,TyArgs.modes]
  have info := (subtype_applied_slots_iff family family _ _ arity).mp actual
  obtain ⟨lower,upper,agree⟩ := pin_at_constraints x i a pin info.2.2.2 info.2.1
  exact endpointTestsObservations x coherent i a
    (lower _ (coherent i).1 agree) (upper _ (coherent i).2.1 agree)

private def withinPoint {n : Nat} (i : Fin n) (a : ClosedAnnotation) : Bound (Fin n) :=
  .within i (reopenGround (positive closed0 a)) (reopenGround (negative closed0 a))

/-- An aligned invariant subtype slot, the emitter's exact demand
anchor, or a point centre row determines both views of a name. -/
def HasInvariantPin (s : Scheme) (i : Fin s.parameters) (a : ClosedAnnotation) : Prop :=
  HasSubtypePin s i a ∨
    s.bounds.findSome? (readAnchorRow i) = some a ∨ withinPoint i a ∈ s.bounds

private theorem pinGivesSameObservations (s : Scheme)
    (x : Assignment s.parameters) (coherent : Coherent x) (holds : FeasibleAt s x)
    (i : Fin s.parameters) (a : ClosedAnnotation) (pinned : HasInvariantPin s i a) :
    ∀ p, DeferredCase.SameObservations (x p i) (paletteAssignment (fun _ : Fin s.parameters => a) p i) := by
  rcases pinned with bySubtype | byDemand | byWithin
  · exact subtypePinObservations s x coherent holds i a bySubtype
  · have got := find_anchor_observations s.bounds x coherent holds.2 i a byDemand
    have built := Ground.cached_views (fun _ : Fin s.parameters => a) i
    intro p
    cases p with
    | producer =>
      change DeferredCase.SameObservations (x .producer i)
        (Ground.cachedAssignment (fun _ => a) .producer i)
      rw [built.1]; exact got.1
    | demand =>
      change DeferredCase.SameObservations (x .demand i)
        (Ground.cachedAssignment (fun _ => a) .demand i)
      rw [built.2]; exact got.2

  · have both := holds.2 _ byWithin
    change x.Within i ((reopenGround (positive closed0 a)).subst x)
      ((reopenGround (negative closed0 a)).subst x) at both
    rw [reopenGround_subst,reopenGround_subst] at both
    exact endpointTestsObservations x coherent i a (fun t => (both.2.2 t).1)
      (fun t => (both.2.2 t).2.2)

/-- When every parameter is pinned by a written invariant row,
any coherent witness can be replaced by the chosen point assignment.
This equivalence ranges over all assignments, not a finite palette. -/
theorem invariantPins_iff (s : Scheme) (a : Fin s.parameters → ClosedAnnotation)
    (pins : ∀ i, HasInvariantPin s i (a i)) :
    FeasibleAt s (paletteAssignment a) ↔ ∃ t, s.Instance t := by
  constructor
  · intro holds
    exact ⟨_,paletteWitnessInstance s a holds⟩
  · rintro ⟨t,valid,x,coherent,rows,body⟩
    have holds : FeasibleAt s x := by
      refine ⟨body.symm ▸ valid,?_⟩
      intro r member
      cases r <;> exact rows _ member
    refine feasibleUnderSameObservations s x (paletteAssignment a)
      (paletteAssignment_coherent a) ?_ holds
    intro p i
    have row := pinGivesSameObservations s x coherent holds i (a i) (pins i) p
    have lhs := Ground.cached_views (fun _ : Fin s.parameters => a i) i
    have rhs := Ground.cached_views a i
    change DeferredCase.SameObservations (x p i) (Ground.cachedAssignment a p i)
    cases p with
    | producer =>
      change DeferredCase.SameObservations (x .producer i)
        (Ground.cachedAssignment (fun _ => a i) .producer i) at row
      rwa [lhs.1,← rhs.1] at row
    | demand =>
      change DeferredCase.SameObservations (x .demand i)
        (Ground.cachedAssignment (fun _ => a i) .demand i) at row
      rwa [lhs.2,← rhs.2] at row

#print axioms feasibleUnderSameObservations
#print axioms pinGivesSameObservations
#print axioms invariantPins_iff

private def tryPinAt {n : Nat} (i : Fin n)
    (as bs : TyArgs (Fin n) .producer) :
    Option {a : ClosedAnnotation // PinAt i a as bs} :=
  match as,bs with
  | .cov l as,.cov r bs => (tryPinAt i as bs).map fun a => ⟨a.val,.cov l r a.property⟩
  | .contra l as,.contra r bs => (tryPinAt i as bs).map fun a => ⟨a.val,.contra l r a.property⟩
  | .unused as,.unused bs => (tryPinAt i as bs).map fun a => ⟨a.val,.unused a.property⟩
  | .inv l u as,.inv r v bs =>
    let atHead : Option {a : ClosedAnnotation // PinAt i a (.inv l u as) (.inv r v bs)} := do
      let a ← Ground.readAnnotation (l.subst (Ground.anyAssignment n))
      if same : l = reopenGround (positive closed0 a) ∧
          u = reopenGround (negative closed0 a) ∧ r = .param i ∧ v = .param i then
        some ⟨a,by rw [same.1,same.2.1,same.2.2.1,same.2.2.2]; exact .here as bs⟩
      else none
    match atHead with
    | some a => some a
    | none => (tryPinAt i as bs).map fun a => ⟨a.val,.inv l u r v a.property⟩
  | _,_ => none
termination_by sizeOf as

private def readPinRow {n : Nat} (i : Fin n) :
    (r : Bound (Fin n)) → Option {a : ClosedAnnotation //
      ∃ family as bs, r = .subtype (.tycon family as) (.tycon family bs) ∧ PinAt i a as bs}
  | .subtype (.tycon f as) (.tycon g bs) =>
    if same : f = g then
      (tryPinAt i as bs).map fun a => ⟨a.val,f,as,bs,by rw [same],a.property⟩
    else none
  | _ => none

private def readWithinPinRow {n : Nat} (i : Fin n) :
    (r : Bound (Fin n)) → Option {a : ClosedAnnotation // r = withinPoint i a}
  | .within j l u => do
    let a ← Ground.readAnnotation (l.subst (Ground.anyAssignment n))
    if point : j = i ∧ l = reopenGround (positive closed0 a) ∧
        u = reopenGround (negative closed0 a) then
      some ⟨a,by rw [point.1,point.2.1,point.2.2]; rfl⟩
    else none
  | _ => none

private def readPin (s : Scheme) (i : Fin s.parameters) :
    Option {a : ClosedAnnotation // HasInvariantPin s i a} :=
  match found : s.bounds.findSome? (readAnchorRow i) with
  | some a => some ⟨a,.inr (.inl found)⟩
  | none =>
    s.bounds.attach.findSome? fun row =>
      match readPinRow i row.val with
      | some candidate =>
        some ⟨candidate.val,.inl (by
          obtain ⟨family,as,bs,written,slot⟩ := candidate.property
          exact ⟨family,as,bs,written ▸ row.property,slot⟩)⟩
      | none =>
        (readWithinPinRow i row.val).map fun candidate =>
          ⟨candidate.val,.inr (.inr (candidate.property ▸ row.property))⟩

private def readPins (s : Scheme) :
    Option {p : Fin s.parameters → ClosedAnnotation // ∀ i, HasInvariantPin s i (p i)} :=
  if found : (List.finRange s.parameters).all (fun i => (readPin s i).isSome) = true then
    let read := fun i => (readPin s i).get (List.all_eq_true.mp found i (List.mem_finRange i))
    some ⟨fun i => (read i).val,fun i => (read i).property⟩
  else none

/-- A closed decision on an open scheme with witnessed point invariants
for every name. A negative answer now rules out every coherent assignment
to the scheme, rather than only one candidate or one finite palette. -/
def decidePinnedScheme? (s : Scheme) : Option Bool := do
  let pin ← readPins s
  checkClosedWitness? s (paletteAssignment pin.val)

theorem decidePinnedScheme_answer_iff (s : Scheme) (b : Bool)
    (out : decidePinnedScheme? s = some b) :
    b = true ↔ ∃ t, s.Instance t := by
  obtain ⟨selected,somePins,found⟩ := Option.bind_eq_some_iff.mp out
  exact (checkClosedWitness_answer_iff s _ b found).trans
    (invariantPins_iff s selected.val selected.property)

#print axioms decidePinnedScheme_answer_iff

/-- Equality of the two views separately, at every actual observation.
This is not equality of syntax and is not inferred from bare subtyping. -/
private def AliasSame {n : Nat} (x : Assignment n) (i j : Fin n) : Prop :=
  ∀ p, DeferredCase.SameObservations (x p i) (x p j)

private theorem aliasSame_refl {n : Nat} (x : Assignment n) (i : Fin n) :
    AliasSame x i i := fun _ _ _ _ => Iff.rfl

private theorem aliasSame_symm {n : Nat} {x : Assignment n} {i j : Fin n}
    (h : AliasSame x i j) : AliasSame x j i :=
  fun p t d q => (h p t d q).symm

private theorem aliasSame_trans {n : Nat} {x : Assignment n} {i j k : Fin n}
    (ij : AliasSame x i j) (jk : AliasSame x j k) : AliasSame x i k :=
  fun p t d q => (ij p t d q).trans (jk p t d q)

/-- The two crosses and the two coherence maps form a cycle of probe
inclusions. No comparison between different cast tables is made. -/
private theorem aliasOfCrosses {n : Nat} (x : Assignment n) (coh : Coherent x)
    (i j : Fin n)
    (intoJ : ∀ t, Guarantees t (x .producer j) (x .demand i))
    (intoI : ∀ t, Guarantees t (x .producer i) (x .demand j)) :
    AliasSame x i j := by
  intro p t d q
  cases p with
  | producer =>
    exact ⟨fun h => intoJ t d q ((coh i).2.2 t d q h),
      fun h => intoI t d q ((coh j).2.2 t d q h)⟩
  | demand =>
    exact ⟨fun h => (coh j).2.2 t d q (intoJ t d q h),
      fun h => (coh i).2.2 t d q (intoI t d q h)⟩

theorem invariantCentre_alias {n : Nat} (x : Assignment n) (coh : Coherent x)
    (i j : Fin n) (h : x.Within i (x .producer j) (x .demand j)) :
    AliasSame x i j :=
  aliasOfCrosses x coh i j (fun t => (h.2.2 t).1) (fun t => (h.2.2 t).2.2)

/-- Recursion visits only corresponding slots. The two endpoint
parameters of each centre must be syntactically the same name. -/
private inductive AliasSlot {n : Nat} (i j : Fin n) :
    TyArgs (Fin n) .producer → TyArgs (Fin n) .producer → Prop
  | here (as bs) : AliasSlot i j (.inv (.param i) (.param i) as) (.inv (.param j) (.param j) bs)
  | cov {as bs} (a b) : AliasSlot i j as bs → AliasSlot i j (.cov a as) (.cov b bs)
  | contra {as bs} (a b) : AliasSlot i j as bs → AliasSlot i j (.contra a as) (.contra b bs)
  | inv {as bs} (a b c d) : AliasSlot i j as bs → AliasSlot i j (.inv a b as) (.inv c d bs)
  | unused {as bs} : AliasSlot i j as bs → AliasSlot i j (.unused as) (.unused bs)

private theorem aliasSlot_order {n : Nat} (x : Assignment n) (coh : Coherent x)
    (i j : Fin n) {as bs : TyArgs (Fin n) .producer}
    (found : AliasSlot i j as bs) (order : SpineOrder (as.subst x) (bs.subst x))
    (valid : (bs.subst x).Valid) : AliasSame x i j := by
  induction found with
  | here as bs =>
    change SpineOrder (.inv (x .producer i) (x .demand i) (as.subst x))
      (.inv (x .producer j) (x .demand j) (bs.subst x)) at order
    have agrees := valid.2.2.1
    cases order with
    | inv lower upper _ =>
      exact aliasOfCrosses x coh i j
        (upper _ (coh j).2.1 agrees) (lower _ (coh j).1 agrees)
  | cov a b e ih =>
    simp only [TyArgs.subst] at order
    cases order with
    | cov _ tail => exact ih tail valid.2
  | contra a b e ih =>
    simp only [TyArgs.subst] at order
    cases order with
    | contra _ tail => exact ih tail valid.2
  | inv a b c d e ih =>
    simp only [TyArgs.subst] at order
    cases order with
    | inv _ _ tail => exact ih tail valid.2.2.2
  | unused e ih =>
    simp only [TyArgs.subst] at order
    cases order with
    | unused tail => exact ih tail valid

private theorem aliasOfAppliedSubtype {n : Nat} (x : Assignment n) (coh : Coherent x)
    (f : Nat) (i j : Fin n) {as bs : TyArgs (Fin n) .producer}
    (found : AliasSlot i j as bs)
    (comparison : Subtype (.tycon f (as.subst x)) (.tycon f (bs.subst x))) :
    AliasSame x i j := by
  have arity : (bs.subst x).modes ≠ [] := by
    cases found <;> simp [TyArgs.subst,TyArgs.modes]
  have checks := (subtype_applied_slots_iff f f _ _ arity).mp comparison
  exact aliasSlot_order x coh i j found checks.2.2.2 checks.2.1

private abbrev AliasPair (n : Nat) := Fin n × Fin n

private abbrev SlotWitness {n : Nat} (as bs : TyArgs (Fin n) .producer) :=
  { ij : AliasPair n // AliasSlot ij.1 ij.2 as bs }

private def centreSlot? {n : Nat}
    (l : Ty (Fin n) .producer) (u : Ty (Fin n) .demand) :
    Option {j : Fin n // l = .param j ∧ u = .param j} :=
  match l,u with
  | .param i,.param j =>
    if same : i = j then some ⟨i,rfl,congrArg Ty.param same.symm⟩
    else none
  | _,_ => none

private def aliasesInSlots {n : Nat} (as bs : TyArgs (Fin n) .producer) :
    List (SlotWitness as bs) :=
  match as,bs with
  | .cov a as,.cov b bs => (aliasesInSlots as bs).map fun h => ⟨h.val,.cov a b h.property⟩
  | .contra a as,.contra b bs => (aliasesInSlots as bs).map fun h => ⟨h.val,.contra a b h.property⟩
  | .unused as,.unused bs => (aliasesInSlots as bs).map fun h => ⟨h.val,.unused h.property⟩
  | .inv l u as,.inv r v bs =>
    let rest := (aliasesInSlots as bs).map fun h => ⟨h.val,AliasSlot.inv l u r v h.property⟩
    match centreSlot? l u,centreSlot? r v with
    | some i,some j =>
      ⟨(i.val,j.val),by
        obtain ⟨i,hl,hu⟩ := i
        obtain ⟨j,hr,hv⟩ := j
        change AliasSlot i j (.inv l u as) (.inv r v bs)
        rw [hl,hu,hr,hv]
        exact .here as bs⟩ :: rest
    | _,_ => rest
  | _,_ => []
termination_by sizeOf as

private def aliasesOfSubtype {n : Nat} (a b : Ty (Fin n) .producer) :
    List {ij : AliasPair n // ∀ x : Assignment n, Coherent x →
      Subtype (a.subst x) (b.subst x) → AliasSame x ij.1 ij.2} :=
  match a,b with
  | .tycon f as,.tycon g bs =>
    if family : f = g then
      (aliasesInSlots as bs).map fun slot =>
        ⟨slot.val,fun x coh sub => by
          subst g
          exact aliasOfAppliedSubtype x coh f _ _ slot.property sub⟩
    else []
  | _,_ => []

private def aliasesInRow {n : Nat} (row : Bound (Fin n)) :
    List {ij : AliasPair n // ∀ x : Assignment n, Coherent x →
      Centers.Holds x row → AliasSame x ij.1 ij.2} :=
  match row with
  | .subtype a b => aliasesOfSubtype a b
  | .within i l u =>
    match centreSlot? l u with
    | none => []
    | some j =>
      [⟨(i,j.val),fun x coh h => by
        obtain ⟨j,lo,hi⟩ := j
        change AliasSame x i j
        change x.Within i (l.subst x) (u.subst x) at h
        rw [lo,hi] at h
        exact invariantCentre_alias x coh i j h⟩]
  | .accepts .. => []

#print axioms invariantCentre_alias
#print axioms aliasOfAppliedSubtype


private abbrev CertifiedAlias (s : Scheme) :=
  { ij : AliasPair s.parameters //
    ∀ x : Assignment s.parameters, Coherent x → FeasibleAt s x → AliasSame x ij.1 ij.2 }

private def originalAliases (s : Scheme) : List (CertifiedAlias s) :=
  s.bounds.attach.flatMap fun r =>
    (aliasesInRow r.val).map fun hit =>
      ⟨hit.val,fun x coh h => hit.property x coh (h.2 r.val r.property)⟩

private def aliasArcs (s : Scheme) : List (AliasPair s.parameters) :=
  let oneWay := (originalAliases s).map Subtype.val
  oneWay ++ oneWay.map Prod.swap

private theorem aliasArcs_sound (s : Scheme) (x : Assignment s.parameters) (coh : Coherent x)
    (holds : FeasibleAt s x) {i j : Fin s.parameters} (edge : (i,j) ∈ aliasArcs s) :
    AliasSame x i j := by
  rcases List.mem_append.mp edge with straight | reverse
  · obtain ⟨p,_,eq⟩ := List.mem_map.mp straight
    have proof := p.property x coh holds
    rw [eq] at proof
    exact proof
  · obtain ⟨p,hit,eq⟩ := List.mem_map.mp reverse
    obtain ⟨cert,_,read⟩ := List.mem_map.mp hit
    have proof := aliasSame_symm (cert.property x coh holds)
    rw [read] at proof
    have left : p.snd = i := congrArg Prod.fst eq
    have right : p.fst = j := congrArg Prod.snd eq
    simpa only [left,right] using proof

private theorem aliasArcs_symm (s : Scheme) {i j : Fin s.parameters}
    (edge : (i,j) ∈ aliasArcs s) : (j,i) ∈ aliasArcs s := by
  rcases List.mem_append.mp edge with straight | reverse
  · exact List.mem_append.mpr (.inr (List.mem_map.mpr ⟨(i,j),straight,rfl⟩))
  · obtain ⟨⟨u,v⟩,one,eq⟩ := List.mem_map.mp reverse
    have first : v = i := (Prod.mk.injEq ..).mp eq |>.1
    have second : u = j := (Prod.mk.injEq ..).mp eq |>.2
    subst v
    subst u
    exact List.mem_append.mpr (.inl one)

private theorem successor_pair {n : Nat} (edges : List (AliasPair n)) (i j : Fin n) :
    j ∈ Ground.cachedSuccessors edges i ↔ (i,j) ∈ edges := by
  rw [Ground.cachedSuccessors_exact]
  change j ∈ edges.filterMap (fun (u,v) => if u = i then some v else none) ↔ (i,j) ∈ edges
  rw [List.mem_filterMap]
  constructor
  · rintro ⟨⟨u,v⟩,member,read⟩
    change (if u = i then some v else none) = some j at read
    by_cases eq : u = i
    · subst u
      have same : v = j := Option.some.inj (by simpa using read)
      exact same ▸ member
    · simp [eq] at read
  · intro member
    exact ⟨(i,j),member,by simp⟩

private def aliasNext (s : Scheme) : Fin s.parameters → List (Fin s.parameters) :=
  Ground.cachedSuccessors (aliasArcs s)

/-- Reflexive/transitive paths in the certified equality graph. This
reachability never rules out a cycle in the graph of names. -/
def AliasConnected (s : Scheme) (i j : Fin s.parameters) : Prop :=
  Ground.Reaches (aliasNext s) i j

private theorem path_trans {n : Nat} {next : Fin n → List (Fin n)} {i j k : Fin n}
    (first : Ground.Reaches next i j) (last : Ground.Reaches next j k) :
    Ground.Reaches next i k := by
  induction last with
  | self => exact first
  | step _ edge ih => exact .step ih edge

private theorem aliasConnected_symm (s : Scheme) {i j : Fin s.parameters}
    (path : AliasConnected s i j) : AliasConnected s j i := by
  change Ground.Reaches (aliasNext s) i j at path
  induction path with
  | self => exact .self
  | @step u v _ reached ih =>
    have forward : (u,v) ∈ aliasArcs s := (successor_pair (aliasArcs s) u v).mp reached
    have reverse : u ∈ aliasNext s v := (successor_pair (aliasArcs s) v u).mpr (aliasArcs_symm s forward)
    exact path_trans (.step .self reverse) ih

theorem aliasConnected_observes (s : Scheme) (x : Assignment s.parameters)
    (coh : Coherent x) (sat : FeasibleAt s x) (i j : Fin s.parameters)
    (path : AliasConnected s i j) : AliasSame x i j := by
  change Ground.Reaches (aliasNext s) i j at path
  induction path with
  | self => exact aliasSame_refl x i
  | @step u v _ next ih =>
    exact aliasSame_trans ih
      (aliasArcs_sound s x coh sat ((successor_pair (aliasArcs s) u v).mp next))

private def aliasNames (s : Scheme) (i : Fin s.parameters) : List (Fin s.parameters) :=
  let unvisited := Ground.remainder (aliasNext s) (List.finRange s.parameters) [i]
  (List.finRange s.parameters).filter (fun j => decide (j ∉ unvisited))

theorem aliasNames_mem (s : Scheme) (i j : Fin s.parameters) :
    j ∈ aliasNames s i ↔ AliasConnected s i j := by
  simpa only [aliasNames,AliasConnected,List.mem_filter,List.mem_finRange,true_and,decide_eq_true_eq]
    using (Ground.remainder_exact (aliasNext s) i j)

/-- A chosen annotation is anchored somewhere in the actual alias class. -/
def AliasAnchored (s : Scheme) (i : Fin s.parameters) (a : ClosedAnnotation) : Prop :=
  ∃ j, AliasConnected s i j ∧ HasInvariantPin s j a

private def readAliasPin (s : Scheme) (i : Fin s.parameters) :
    Option {a : ClosedAnnotation // AliasAnchored s i a} :=
  (aliasNames s i).attach.findSome? fun j =>
    (readPin s j.val).map fun pin =>
      ⟨pin.val,j.val,(aliasNames_mem s i j.val).mp j.property,pin.property⟩

private def readAliasPins (s : Scheme) :
    Option {a : Fin s.parameters → ClosedAnnotation // ∀ i, AliasAnchored s i (a i)} :=
  if full : (List.finRange s.parameters).all (fun i => (readAliasPin s i).isSome) = true then
    let picked := fun i => (readAliasPin s i).get (List.all_eq_true.mp full i (List.mem_finRange i))
    some ⟨fun i => (picked i).val,fun i => (picked i).property⟩
  else none

theorem aliasAnchors_iff (s : Scheme) (a : Fin s.parameters → ClosedAnnotation)
    (pins : ∀ i, AliasAnchored s i (a i)) :
    FeasibleAt s (paletteAssignment a) ↔ ∃ t, s.Instance t := by
  constructor
  · intro holds
    exact ⟨_,paletteWitnessInstance s a holds⟩
  · rintro ⟨t,valid,x,coh,rows,body⟩
    have sat : FeasibleAt s x := by
      refine ⟨body.symm ▸ valid,?_⟩
      intro row mem
      cases row <;> exact rows _ mem
    refine feasibleUnderSameObservations s x (paletteAssignment a)
      (paletteAssignment_coherent a) ?_ sat
    intro p i
    obtain ⟨j,path,anchor⟩ := pins i
    have same := aliasConnected_observes s x coh sat i j path p
    have pinned := pinGivesSameObservations s x coh sat j (a i) anchor p
    have left := Ground.cached_views (fun _ : Fin s.parameters => a i) j
    have right := Ground.cached_views a i
    cases p with
    | producer =>
      change DeferredCase.SameObservations (x .producer j)
        (Ground.cachedAssignment (fun _ => a i) .producer j) at pinned
      change DeferredCase.SameObservations (x .producer i) (Ground.cachedAssignment a .producer i)
      rw [left.1] at pinned
      rw [right.1]
      exact fun t d q => (same t d q).trans (pinned t d q)
    | demand =>
      change DeferredCase.SameObservations (x .demand j)
        (Ground.cachedAssignment (fun _ => a i) .demand j) at pinned
      change DeferredCase.SameObservations (x .demand i) (Ground.cachedAssignment a .demand i)
      rw [left.2] at pinned
      rw [right.2]
      exact fun t d q => (same t d q).trans (pinned t d q)

def decideAliasPinned? (s : Scheme) : Option Bool := do
  let choice ← readAliasPins s
  checkClosedWitness? s (paletteAssignment choice.val)

theorem decideAliasPinned_answer_iff (s : Scheme) (b : Bool)
    (answer : decideAliasPinned? s = some b) :
    b = true ↔ ∃ t, s.Instance t := by
  obtain ⟨selection,_,found⟩ := Option.bind_eq_some_iff.mp answer
  exact (checkClosedWitness_answer_iff s _ b found).trans
    (aliasAnchors_iff s selection.val selection.property)

#print axioms aliasConnected_observes
#print axioms aliasNames_mem
#print axioms aliasAnchors_iff
#print axioms decideAliasPinned_answer_iff



private theorem aliasNames_congr (s : Scheme) {i j : Fin s.parameters}
    (path : AliasConnected s i j) : aliasNames s i = aliasNames s j := by
  unfold aliasNames
  apply List.filter_congr
  intro k _
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq, Ground.remainder_exact]
  exact ⟨path_trans (aliasConnected_symm s path),path_trans path⟩

private def aliasRepresentative (s : Scheme) (i : Fin s.parameters) : Fin s.parameters :=
  (aliasNames s i).headD i

private theorem aliasRepresentative_connected (s : Scheme) (i : Fin s.parameters) :
    AliasConnected s i (aliasRepresentative s i) := by
  apply (aliasNames_mem s i _).mp
  unfold aliasRepresentative
  have self : i ∈ aliasNames s i := (aliasNames_mem s i i).mpr .self
  cases list : aliasNames s i with
  | nil => rw [list] at self; contradiction
  | cons v tail => simp

private theorem aliasRepresentative_eq (s : Scheme) {i j : Fin s.parameters}
    (same : AliasConnected s i j) : aliasRepresentative s i = aliasRepresentative s j := by
  have list := aliasNames_congr s same
  have self : i ∈ aliasNames s i := (aliasNames_mem s i i).mpr .self
  cases hit : aliasNames s i with
  | nil => rw [hit] at self; contradiction
  | cons v tail => simp only [aliasRepresentative,hit,← list,List.headD_cons]

private theorem aliasRepresentative_idem (s : Scheme) (i : Fin s.parameters) :
    aliasRepresentative s (aliasRepresentative s i) = aliasRepresentative s i :=
  (aliasRepresentative_eq s (aliasRepresentative_connected s i)).symm

private def centersOf (s : Scheme) : List (Fin s.parameters) :=
  (List.finRange s.parameters).filter (fun i => decide (aliasRepresentative s i = i))

private theorem repr_mem_centers (s : Scheme) (i : Fin s.parameters) :
    aliasRepresentative s i ∈ centersOf s := by
  simp only [centersOf,List.mem_filter,List.mem_finRange,true_and,decide_eq_true_eq]
  exact aliasRepresentative_idem s i

private def centerIndex (s : Scheme) (i : Fin s.parameters) : Fin (centersOf s).length :=
  ⟨(centersOf s).idxOf (aliasRepresentative s i),
    List.idxOf_lt_length_iff.mpr (repr_mem_centers s i)⟩

private def centerAtIndex (s : Scheme) (i : Fin (centersOf s).length) : Fin s.parameters :=
  (centersOf s)[i.val]

private theorem centerIndex_read (s : Scheme) (i : Fin s.parameters) :
    centerAtIndex s (centerIndex s i) = aliasRepresentative s i :=
  List.getElem_idxOf (List.idxOf_lt_length_iff.mpr (repr_mem_centers s i))

/-- Contract precisely the equivalence classes of discovered alias paths.
Unanchored components remain quantified; they are not filled with top,
bottom, or a preferred annotation. The list of original rows is retained
and consistently renamed into the smaller index set. -/
def compactAliasPacket (s : Scheme) : Scheme :=
  ⟨(centersOf s).length,s.bounds.map (Application.mapBound (centerIndex s)),
    Application.rename (centerIndex s) s.body⟩

private def expandCompact (s : Scheme) (x : Assignment (compactAliasPacket s).parameters) :
    Assignment s.parameters :=
  fun p i => x p (centerIndex s i)

private def restrictToCenters (s : Scheme) (x : Assignment s.parameters) :
    Assignment (compactAliasPacket s).parameters :=
  fun p i => x p (centerAtIndex s i)

private theorem compact_feasible_iff (s : Scheme)
    (x : Assignment (compactAliasPacket s).parameters) :
    FeasibleAt (compactAliasPacket s) x ↔ FeasibleAt s (expandCompact s x) := by
  have body := Application.subst_rename (centerIndex s) x s.body
  constructor
  · intro h
    refine ⟨body ▸ h.1,?_⟩
    intro row mem
    apply (Application.holds_renamed (centerIndex s) x row).mp
    apply h.2
    exact List.mem_map.mpr ⟨row,mem,rfl⟩
  · intro h
    refine ⟨body.symm ▸ h.1,?_⟩
    intro row mem
    obtain ⟨prior,priorMem,eq⟩ := List.mem_map.mp mem
    rw [← eq]
    exact (Application.holds_renamed (centerIndex s) x prior).mpr (h.2 prior priorMem)

private theorem instance_iff_feasible (s : Scheme) :
    (∃ t, s.Instance t) ↔ ∃ x : Assignment s.parameters, Coherent x ∧ FeasibleAt s x := by
  constructor
  · rintro ⟨t,valid,x,coh,rows,body⟩
    refine ⟨x,coh,body.symm ▸ valid,?_⟩
    intro row mem
    cases row <;> exact rows _ mem
  · rintro ⟨x,coh,h⟩
    exact ⟨_,feasibleInstance s x coh h⟩

/-- No solution is lost or introduced by contraction. In the forward
direction an arbitrary witness is normalized by observational equivalence,
not by a claim that two observed types have equal syntax. -/
theorem compactAliasPacket_iff (s : Scheme) :
    (∃ t, (compactAliasPacket s).Instance t) ↔ ∃ t, s.Instance t := by
  rw [instance_iff_feasible, instance_iff_feasible]
  constructor
  · rintro ⟨x,coh,h⟩
    exact ⟨expandCompact s x,fun i => coh (centerIndex s i),(compact_feasible_iff s x).mp h⟩
  · rintro ⟨x,coh,h⟩
    let y := restrictToCenters s x
    have hy : Coherent y := fun i => coh (centerAtIndex s i)
    have he : Coherent (expandCompact s y) := fun i => hy (centerIndex s i)
    refine ⟨y,hy,(compact_feasible_iff s y).mpr
      (feasibleUnderSameObservations s x (expandCompact s y) he ?_ h)⟩
    intro p i
    change DeferredCase.SameObservations (x p i) (x p (centerAtIndex s (centerIndex s i)))
    rw [centerIndex_read]
    exact aliasConnected_observes s x coh h i _ (aliasRepresentative_connected s i) p

theorem compactAliasPacket_count_le (s : Scheme) :
    (compactAliasPacket s).parameters ≤ s.parameters := by
  change (centersOf s).length ≤ s.parameters
  have h := List.length_filter_le (fun i => decide (aliasRepresentative s i = i)) (List.finRange s.parameters)
  simpa only [centersOf,List.length_finRange] using h

#print axioms compactAliasPacket_iff
#print axioms compactAliasPacket_count_le

/-- The new comparison and the earlier exact primitive phase share the
same existential specification. Neither converts unknown into failure. -/
def decideScheme? (s : Scheme) : Option Bool :=
  match decideAliasPinned? s with
  | some answer => some answer
  | none => primitiveSchemeDecision s

theorem decideScheme_answer_iff (s : Scheme) (b : Bool)
    (found : decideScheme? s = some b) :
    b = true ↔ ∃ t, s.Instance t := by
  cases read : decideAliasPinned? s with
  | none => exact primitiveSchemeDecision_exact s b (by simpa [decideScheme?,read] using found)
  | some yes =>
    have eq : yes = b := Option.some.inj (by simpa [decideScheme?,read] using found)
    subst b
    exact decideAliasPinned_answer_iff s yes read

/-- Exact source typability whenever the structural emitter and one of
the certified phases decide it. This is not wired into public infer. -/
def decideEmitted? (env : Env) (e : Expr) : Option Bool :=
  match emitLexical env e with
  | none => some false
  | some s => decideScheme? s

theorem decideEmitted_answer_iff (env : Env) (e : Expr) (b : Bool)
    (found : decideEmitted? env e = some b) :
    b = true ↔ ∃ t : MonoTy, Typing env e t := by
  cases read : emitLexical env e with
  | none =>
    have eq : false = b := Option.some.inj (by simpa [decideEmitted?,read] using found)
    subst b
    exact ⟨fun no => False.elim (Bool.false_ne_true no),
      fun typed => False.elim (emitLexical_none_untypable read typed)⟩
  | some s =>
    have checked := decideScheme_answer_iff s b (by simpa [decideEmitted?,read] using found)
    exact checked.trans ((Iff.intro
      (fun ⟨t,instance_⟩ => ⟨s,t,read,instance_⟩)
      (fun ⟨packet,t,found,instance_⟩ => by
        cases Option.some.inj (read.symm.trans found)
        exact ⟨t,instance_⟩)).trans (emitLexical_inhabited_iff_typable env e))

#print axioms decideScheme_answer_iff
#print axioms decideEmitted_answer_iff
end AppliedResiduation

end Compositional

end Yulang.Goal.Impl
