import Yulang.I143CapturedUpper680
import Yulang.I143AnnotatedFamily680
import Yulang.I143OrderedArrowMeet680

/-! A second structured-upper checker, on any finite rigid telescope.
Its three source references carry actual binder indices. They may agree
or differ; no merging or instantiation of distinct indices is assumed.
Rows and the entire structured upper still have to be captured. -/
namespace Yulang.I143.C680.AxesUpper
open Yulang.I143.C679
open StructuredUpper (Capture)
open Common (Ty Subtype Row arrow rowLe)
open Core.PresenceGeneration (TyTerm RowTerm CompTerm extend)
open CommonEffectRequestGeneration (Computation localEnv)
open CommonEffectFormula (Formula)
open CommonEffectPolarity (goodFormula localsOrientation forall_extremal_exact extremalSubstitution)
open Yulang.I143.C678.ScopedLower (conj conj_exact)
open NoFiniteProbes (edge inner varying outerWith)

variable {scopes n : Nat} {α β : Type}

abbrev View (n : Nat) (β α : Type) := CapturedBounds.View β (α ⊕ Fin n)

def left (ri ro : Row) (r : Ty) (a b c : Ty) : Ty :=
  arrow (edge (edge a b) c) ri r ro

theorem axes_conditions (i j k : Fin n)
    (ri ro si so di dr : Row) (r result domainArg domainRes : Ty) :
    (∀ ls : Fin n → Ty, Subtype (left ri ro r (ls i) (ls j) (ls k))
      (arrow (arrow domainArg di domainRes dr) si result so)) ↔
      Subtype (edge .bottom .top) domainArg ∧ Subtype domainRes .bottom ∧ rowLe dr Common.rowEmpty ∧
        rowLe si ri ∧ Subtype r result ∧ rowLe ro so := by
  constructor
  · intro all
    apply (StructuredUpper.structured _ _ _ _ _ _ _ _ _ _).mp
    intro a
    exact all (fun _ => a)
  · rintro ⟨dom,res,outRow,outerIn,rout,outerOut⟩ ls
    apply (Common.common_arrow_iff _ _ _ _ _ _ _ _).mpr
    refine ⟨(Common.common_arrow_iff _ _ _ _ _ _ _ _).mpr ⟨?_,Common.rowEmpty_le _,
      Common.subtype_trans res (CommonEffectTypeNormalisation.bottom_subtype _),outRow⟩,
      outerIn,rout,outerOut⟩
    exact Common.subtype_trans (ArrowJoin.arrow_mono _ _
      (CommonEffectTypeNormalisation.bottom_subtype _) (CommonEffectTypeNormalisation.subtype_top _)) dom

structure Axes (n : Nat) (α : Type) where
  inputAxis : Fin n
  outputAxis : Fin n
  outerAxis : Fin n
  names : Capture α

def sourceSide (i j k : Fin n) (ri ro : RowTerm α) (result : TyTerm α) : TyTerm (α ⊕ Fin n) :=
  let u : TyTerm (α ⊕ Fin n) := .var (.inr i)
  let v : TyTerm (α ⊕ Fin n) := .var (.inr j)
  let w : TyTerm (α ⊕ Fin n) := .var (.inr k)
  let shape := TyTerm.arrow (.arrow u .empty v .empty) .empty w .empty
  .arrow shape (ri.rename Sum.inl) (result.rename Sum.inl) (ro.rename Sum.inl)

def Axes.sides (a : Axes n α) : TyTerm (α ⊕ Fin n) × TyTerm (α ⊕ Fin n) :=
  let c := a.names
  let first := sourceSide a.inputAxis a.outputAxis a.outerAxis c.incoming c.outgoing c.result
  let d := TyTerm.arrow (c.domainArg.rename Sum.inl) (c.domainIncoming.rename Sum.inl)
    (c.domainRes.rename Sum.inl) (c.domainOutgoing.rename Sum.inl)
  let last := TyTerm.arrow d (c.targetIncoming.rename Sum.inl) (c.targetResult.rename Sum.inl)
    (c.targetOutgoing.rename Sum.inl)
  (first,last)

def Axes.lower (a : Axes n α) : Formula scopes α := a.names.lower

def Axes.Holds (a : Axes n α) (e : α → Computation) (ls : Fin n → Ty) : Prop :=
  Subtype (a.sides.1.eval Common.model (localEnv e ls))
    (a.sides.2.eval Common.model (localEnv e ls))

theorem Axes.lower_exact (a : Axes n α) (e : α → Computation) :
    (a.lower (scopes := scopes)).Holds e ↔ ∀ ls, a.Holds e ls := by
  unfold Axes.Holds Axes.sides sourceSide
  simp only [TyTerm.eval,TyTerm.eval_rename,RowTerm.eval_rename,
    CommonEffectRequestGeneration.localEnv_comp_inl]
  exact (axes_conditions a.inputAxis a.outputAxis a.outerAxis _ _ _ _ _ _ _ _ _ _).symm

def drop (x : α ⊕ Fin n) : CompTerm α :=
  match x with | .inl a => .var a | .inr _ => .pure .bottom

def recognise [DecidableEq α] (source target : TyTerm (α ⊕ Fin n)) : Option (Axes n α) :=
  match source,target with
  | .arrow (.arrow (.arrow (.var (.inr i)) .empty (.var (.inr j)) .empty)
      .empty (.var (.inr k)) .empty) ri r ro,
    .arrow (.arrow d ei q eo) ti t to =>
    let data : Axes n α := ⟨i,j,k,
      ⟨ri.subst drop,ro.subst drop,ti.subst drop,to.subst drop,ei.subst drop,eo.subst drop,
        r.subst drop,t.subst drop,d.subst drop,q.subst drop⟩⟩
    if (source,target) = data.sides then some data else none
  | _,_ => none

theorem recognise_exact [DecidableEq α] (source target : TyTerm (α ⊕ Fin n)) (a : Axes n α)
    (tested : recognise source target = some a) : (source,target) = a.sides := by
  unfold recognise at tested
  split at tested
  next i j k ri r ro d ei q eo ti t to =>
    dsimp only at tested
    split at tested
    next eq =>
      cases tested
      exact eq
    next => contradiction
  next => contradiction

/-! The second certificate does not assume the *upper* is shaped as an
arrow. The verified inequality between binder identities is what makes
the ordered-domain two-test envelope exact here. -/
structure Envelope (n : Nat) (α : Type) where
  i : Fin n
  j : Fin n
  k : Fin n
  different : i ≠ j
  incoming : RowTerm α
  outgoing : RowTerm α
  result : TyTerm α
  upper : TyTerm α

def Envelope.sides (a : Envelope n α) : TyTerm (α ⊕ Fin n) × TyTerm (α ⊕ Fin n) :=
  (sourceSide a.i a.j a.k a.incoming a.outgoing a.result, a.upper.rename Sum.inl)

def Envelope.lower (a : Envelope n α) : Formula scopes α :=
  let dom := TyTerm.arrow (.arrow .bottom .empty .top .empty) .empty .bottom .empty
  .core (.tyLe (.arrow dom a.incoming a.result a.outgoing) a.upper)

def Envelope.Holds (a : Envelope n α) (e : α → Computation) (ls : Fin n → Ty) : Prop :=
  Subtype (a.sides.1.eval Common.model (localEnv e ls))
    (a.sides.2.eval Common.model (localEnv e ls))

theorem Envelope.lower_exact (a : Envelope n α) (e : α → Computation) :
    (a.lower (scopes := scopes)).Holds e ↔ ∀ ls, a.Holds e ls := by
  unfold Envelope.Holds Envelope.sides sourceSide
  simp only [TyTerm.eval,TyTerm.eval_rename,RowTerm.eval_rename,
    CommonEffectRequestGeneration.localEnv_comp_inl]
  exact (OrderedArrowMeet.universal a.i a.j a.k a.different _ _ _ _).symm

def recogniseEnvelope [DecidableEq α] (source target : TyTerm (α ⊕ Fin n)) : Option (Envelope n α) :=
  match source with
  | .arrow (.arrow (.arrow (.var (.inr i)) .empty (.var (.inr j)) .empty)
      .empty (.var (.inr k)) .empty) ri r ro =>
    if h : i ≠ j then
      let data : Envelope n α := ⟨i,j,k,h,ri.subst drop,ro.subst drop,r.subst drop,target.subst drop⟩
      if (source,target) = data.sides then some data else none
    else none
  | _ => none

theorem recogniseEnvelope_exact [DecidableEq α] (source target : TyTerm (α ⊕ Fin n))
    (a : Envelope n α) (tested : recogniseEnvelope source target = some a) :
    (source,target) = a.sides := by
  unfold recogniseEnvelope at tested
  split at tested
  next i j k ri r ro =>
    split at tested
    next h =>
      dsimp only at tested
      split at tested
      next eq =>
        cases tested
        exact eq
      next => contradiction
    next => contradiction
  next => contradiction

inductive Certificate (n : Nat) (α : Type) where
  | structured (a : Axes n α)
  | envelope (a : Envelope n α)

def Certificate.sides : Certificate n α → TyTerm (α ⊕ Fin n) × TyTerm (α ⊕ Fin n)
  | .structured a => a.sides
  | .envelope a => a.sides

def Certificate.lower : Certificate n α → Formula scopes α
  | .structured a => a.lower
  | .envelope a => a.lower

def Certificate.Holds (c : Certificate n α) (e : α → Computation) (ls : Fin n → Ty) : Prop :=
  Subtype (c.sides.1.eval Common.model (localEnv e ls))
    (c.sides.2.eval Common.model (localEnv e ls))

theorem Certificate.lower_exact (c : Certificate n α) (e : α → Computation) :
    (c.lower (scopes := scopes)).Holds e ↔ ∀ ls, c.Holds e ls := by
  cases c with
  | structured a => exact a.lower_exact e
  | envelope a => exact a.lower_exact e

def recogniseEither [DecidableEq α] (l r : TyTerm (α ⊕ Fin n)) : Option (Certificate n α) :=
  match recognise l r with
  | some c => some (.structured c)
  | none => (recogniseEnvelope l r).map Certificate.envelope

theorem recogniseEither_exact [DecidableEq α] (l r : TyTerm (α ⊕ Fin n))
    (c : Certificate n α) (yes : recogniseEither l r = some c) : (l,r) = c.sides := by
  unfold recogniseEither at yes
  split at yes
  next a matched =>
    cases yes
    exact recognise_exact l r a matched
  next =>
    obtain ⟨a,matched,rfl⟩ := Option.map_eq_some_iff.mp yes
    exact recogniseEnvelope_exact l r a matched

def extract [DecidableEq α] (v : View n β α) : Formula scopes β → Option (Certificate n α)
  | .core (.tyLe l r) =>
    (CapturedBounds.lower v l).bind fun l' =>
      (CapturedBounds.lower v r).bind fun r' => recogniseEither l' r'
  | _ => none

theorem extract_exact [DecidableEq α] (v : View n β α) (f : Formula scopes β) (c : Certificate n α)
    (checked : extract v f = some c) (e : α → Computation) (ls : Fin n → Ty)
    (actual : β → Computation) (agrees : CapturedBounds.Agrees v actual (localEnv e ls)) :
    f.Holds actual ↔ c.Holds e ls := by
  unfold extract at checked
  split at checked
  next l r =>
    simp only [Option.bind_eq_some_iff] at checked
    obtain ⟨l',hl,r',hr,done⟩ := checked
    have rebuilt := recogniseEither_exact _ _ _ done
    have el := congrArg Prod.fst rebuilt
    have er := congrArg Prod.snd rebuilt
    change l' = c.sides.1 at el
    change r' = c.sides.2 at er
    subst l'
    subst r'
    change Subtype (l.eval Common.model actual) (r.eval Common.model actual) ↔ _
    rw [← CapturedBounds.lower_exact _ _ _ agrees _ _ hl,
      ← CapturedBounds.lower_exact _ _ _ agrees _ _ hr]
    rfl
  next => contradiction

/-- Try two inexpensive *orientation* certificates, each sound for
every assignment by monotonicity. Failure leaves the quantifier;
there is no search over concrete types or exponential bit vectors. -/
def erasePreferred (f : Formula scopes (α ⊕ Fin n)) : Formula scopes α :=
  if goodFormula (localsOrientation (fun _ => false)) f then
    f.subst (extremalSubstitution (fun _ => false))
  else if goodFormula (localsOrientation (fun _ => true)) f then
    f.subst (extremalSubstitution (fun _ => true))
  else .forallTypes n f

theorem erasePreferred_exact (f : Formula scopes (α ⊕ Fin n)) (e : α → Computation) :
    (erasePreferred f).Holds e ↔ (Formula.forallTypes n f).Holds e := by
  unfold erasePreferred
  split
  next yes => exact forall_extremal_exact f _ yes e
  next no =>
    split
    next yes => exact forall_extremal_exact f _ yes e
    next => rfl

structure Parts (scopes n : Nat) (β α : Type) where
  tests : List (Certificate n α)
  residual : Formula scopes β

def leaf [DecidableEq α] (v : View n β α) (f : Formula scopes β) : Parts scopes n β α :=
  match extract v f with
  | some test => ⟨[test],.core .top⟩
  | none => ⟨[],f⟩

def factor [DecidableEq α] : {β : Type} → View n β α → Formula scopes β → Parts scopes n β α
  | _, v, .and a b =>
    let p := factor v a
    let q := factor v b
    ⟨p.tests ++ q.tests,.and p.residual q.residual⟩
  | _, v, .existsSlot a =>
    let p := factor (CapturedBounds.slot v) a
    ⟨p.tests,.existsSlot p.residual⟩
  | _, v, .existsTypes n a =>
    let p := factor (CapturedBounds.tel v) a
    ⟨p.tests,.existsTypes n p.residual⟩
  | _, v, f => leaf v f

def All (tests : List (Certificate n α)) (e : α → Computation) (ls : Fin n → Common.Ty) : Prop :=
  ∀ t ∈ tests, t.Holds e ls

theorem leaf_exact [DecidableEq α] (v : View n β α) (f : Formula scopes β)
    (e : α → Computation) (ls : Fin n → Common.Ty) (actual : β → Computation)
    (agrees : CapturedBounds.Agrees v actual (localEnv e ls)) :
    f.Holds actual ↔ All (leaf v f).tests e ls ∧ (leaf v f).residual.Holds actual := by
  unfold leaf
  split
  next c h =>
    simpa [All,Formula.Holds,Core.PresenceGeneration.Formula.Holds] using
      extract_exact _ _ _ h _ _ _ agrees
  next => simp [All]

theorem factor_exact [DecidableEq α] (f : Formula scopes β) (v : View n β α)
    (e : α → Computation) (ls : Fin n → Common.Ty) (actual : β → Computation)
    (agrees : CapturedBounds.Agrees v actual (localEnv e ls)) :
    f.Holds actual ↔ All (factor v f).tests e ls ∧ (factor v f).residual.Holds actual := by
  induction f with
  | and a b ha hb =>
    simp only [factor,Formula.Holds,All,List.mem_append,or_imp,forall_and]
    exact (and_congr (ha v actual agrees) (hb v actual agrees)).trans and_and_and_comm
  | existsSlot a ha =>
    simp only [factor,Formula.Holds]
    exact (exists_congr (fun w => ha _ _ (CapturedBounds.slot_agrees _ _ _ agrees w))).trans
      ⟨fun ⟨w,v,r⟩ => ⟨v,w,r⟩,fun ⟨v,w,r⟩ => ⟨w,v,r⟩⟩
  | existsTypes n a ha =>
    simp only [factor,Formula.Holds]
    exact (exists_congr (fun w => ha _ _ (CapturedBounds.tel_agrees _ _ _ agrees w))).trans
      ⟨fun ⟨w,v,r⟩ => ⟨v,w,r⟩,fun ⟨v,w,r⟩ => ⟨w,v,r⟩⟩
  | core | rowLe | or | forallTypes => exact leaf_exact _ _ _ _ _ agrees

def compact [DecidableEq α] (f : Formula scopes (α ⊕ Fin n)) : Formula scopes α :=
  let p := factor some f
  .and (conj (p.tests.map Certificate.lower)) (erasePreferred p.residual)

theorem compact_exact [DecidableEq α] (f : Formula scopes (α ⊕ Fin n)) (e : α → Computation) :
    (compact f).Holds e ↔ (Formula.forallTypes n f).Holds e := by
  let p := factor some f
  change (conj (p.tests.map Certificate.lower)).Holds e ∧
    (erasePreferred p.residual).Holds e ↔ ∀ ls : Fin n → Common.Ty, f.Holds (localEnv e ls)
  rw [conj_exact,erasePreferred_exact]
  have hf (ls : Fin n → Common.Ty) :
      f.Holds (localEnv e ls) ↔ All p.tests e ls ∧ p.residual.Holds (localEnv e ls) := by
    exact factor_exact _ _ _ _ _ (fun x y eq => congrArg (localEnv e ls) (Option.some.inj eq))
  constructor
  · rintro ⟨tests,rem⟩ ls
    refine (hf ls).mpr ⟨?_,rem ls⟩
    intro t h
    exact (t.lower_exact e).mp
      (tests t.lower (List.mem_map.mpr ⟨t,h,rfl⟩)) ls
  · intro all
    refine ⟨?_,fun ls => ((hf ls).mp (all ls)).2⟩
    intro g found
    obtain ⟨t,h,rfl⟩ := List.mem_map.mp found
    exact (t.lower_exact e).mpr (fun ls => ((hf ls).mp (all ls)).1 t h)

def rebuild [DecidableEq α] : (n : Nat) → Formula scopes (α ⊕ Fin n) → Formula scopes α
  | 1, a => compact a
  | n, a => .forallTypes n a

theorem rebuild_exact [DecidableEq α] (n : Nat) (a : Formula scopes (α ⊕ Fin n))
    (e : α → Computation) : (rebuild n a).Holds e ↔ (Formula.forallTypes n a).Holds e := by
  cases n with
  | zero => rfl
  | succ n =>
    cases n with
    | zero => exact compact_exact a e
    | succ n => rfl

def pass : {β : Type} → [DecidableEq β] → Formula scopes β → Formula scopes β
  | _, _, .core a => .core a
  | _, _, .rowLe a b => .rowLe a b
  | _, _, .and a b => .and (pass a) (pass b)
  | _, _, .or a b => .or (pass a) (pass b)
  | _, _, .existsSlot a => .existsSlot (pass a)
  | _, _, .existsTypes n a => .existsTypes n (pass a)
  | _, _, .forallTypes _ a => compact (pass a)

theorem pass_exact : {β : Type} → (d : DecidableEq β) → (f : Formula scopes β) →
    (e : β → Computation) → (@pass scopes β d f).Holds e ↔ f.Holds e
  | _, _, .core _, _ | _, _, .rowLe .., _ => Iff.rfl
  | _, d, .and a b, e => and_congr (pass_exact d a e) (pass_exact d b e)
  | _, d, .or a b, e => or_congr (pass_exact d a e) (pass_exact d b e)
  | _, d, .existsSlot a, e => by
    letI := d
    exact exists_congr (fun _ => pass_exact inferInstance a _)
  | _, d, .existsTypes _ a, e => by
    letI := d
    exact exists_congr (fun _ => pass_exact inferInstance a _)
  | _, d, .forallTypes n a, e => by
    letI := d
    exact (compact_exact (pass a) e).trans (forall_congr' fun _ => pass_exact inferInstance a _)

end Yulang.I143.C680.AxesUpper
