import Yulang.GeneralDeclarativeI65I74SurfaceA2I121Goal627
import Yulang.GeneralDeclarativeI65I74SurfaceA2I120Reads626
import Yulang.GeneralDeclarativeI65I74SurfaceA2I119Roster623
import Yulang.GeneralDeclarativeI65I74SurfaceA2I119TerminalChild623

namespace Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I121
open SurfaceA1Goal570 (receiverType itemType returned rhsType labelKey)

def expectedRelease (f : Document) (c : Report) (x : ProducerOrigin) : Release :=
  ⟨c.releaseRoot,c.left,c.right,x.seed,
    roster f.registry (.root f.producer.method),
    roster f.registry (.child x.leftClause.role x.tokenName),
    roster f.registry (.child x.rightClause.role x.tokenName),
    [⟨I118.address f.size c.releaseRoot .first,
      whereSite f.registry c.releaseRoot x.rootImpl false x.leftClause,x.leftOut⟩,
     ⟨I118.address f.size c.releaseRoot .second,
      whereSite f.registry c.releaseRoot x.rootImpl true x.rightClause,x.rightOut⟩,
     ⟨I118.address f.size c.releaseRoot .parent,
      outputSite f.registry c.releaseRoot x.rootImpl x.out x.rhs,x.rootOut⟩],
    ⟨f.producerRow,c.releaseRoot⟩,true⟩

theorem expected_release_exact (f : Document) (c : Report) (x : ProducerOrigin) :
    ExactRelease f c x (expectedRelease f c x) :=
  ⟨rfl,rfl,rfl,rfl,roster_matches_authored_order623 _ _,roster_matches_authored_order623 _ _,
    roster_matches_authored_order623 _ _,rfl,rfl,rfl⟩

set_option maxHeartbeats 1500000 in
theorem actual_producer_reads_its_authored_fields {f : Document} {c : Report} {x : ProducerOrigin}
    (h : AuthoredProducer f c x) : produce f = some (expectedRelease f c x) := by
  have seed := (enum_lookup_matches_authored_position623 _ _ _ _).mpr h.seed
  have out := (enum_lookup_matches_authored_position623 _ _ _ _).mpr h.ctorEnum
  have rr := (role_lookup_matches_authored_position623 _ _ _).mpr h.rootRole
  have root := (selected_roster_matches_source623 _ _ _).mpr h.root
  have left := (selected_roster_matches_source623 _ _ _).mpr h.left
  have right := (selected_roster_matches_source623 _ _ _).mpr h.right
  obtain ⟨ls,hlit⟩ := h.leftBody
  obtain ⟨rs,hrlit⟩ := h.rightBody
  have lchild : child f.registry c.left x.leftClause = some (x.leftOut,x.leftName) :=
    (terminal_child_iff_written_literal623 _ _ _ _ _).mpr
      ⟨x.leftImpl,x.leftRole,x.leftTag,ls,h.leftRow,h.leftRole,h.leftChildren,h.leftMethod,
        h.leftAssoc,h.leftResult,hlit,h.leftOutput,h.leftEnum⟩
  have rchild : child f.registry c.right x.rightClause = some (x.rightOut,x.rightName) :=
    (terminal_child_iff_written_literal623 _ _ _ _ _).mpr
      ⟨x.rightImpl,x.rightRole,x.rightTag,rs,h.rightRow,h.rightRole,h.rightChildren,h.rightMethod,
        h.rightAssoc,h.rightResult,hrlit,h.rightOutput,h.rightEnum⟩
  obtain ⟨vl,vr,vo⟩ := I120.authored_reads_execute626 _ _ _ _ _ _ h.reads
  have hrow : f.registry[c.releaseRoot]? = some (.impl x.rootImpl) := h.rootRow
  unfold produce
  simp only [h.singleton,seed,root,hrow,h.head,rr,h.children,h.rootOutput,
    h.leftBinder,h.rightBinder,h.rootAssoc,h.rootResult,h.rootMethod,left,right,lchild,rchild,
    vl,vr,vo,out,h.ctor,Option.bind_eq_bind,Option.bind_some,bne_self_eq_false,Bool.false_or,
    Bool.or_self,expectedRelease]
  rfl

def expectedRead (f : Document) (c : Report) (x : ProducerOrigin) : FreshRead :=
  let out := I118.address f.size c.releaseRoot .parent
  ⟨⟨⟨f.producerRow,c.releaseRoot⟩,out,f.useSite,1⟩,none,x.rootOut,
    ⟨out,argumentSlot f,.equal⟩,1⟩

theorem expected_read_exact (f : Document) (c : Report) (x : ProducerOrigin) :
    ExactRead f c x (expectedRead f c x) :=
  ⟨rfl,rfl,rfl,rfl,rfl⟩


theorem released_value_controls_the_actual_recursion_argument {f : Document} {c : Report}
    {x : ProducerOrigin} (h : AuthoredProducer f c x) :
    releaseRead f (expectedRelease f c x) =
      if f.recursion.annotation = x.outName then some (expectedRead f c x) else none := by
  have row : f.registry[c.releaseRoot]? = some (.impl x.rootImpl) := h.rootRow
  have hi : c.releaseRoot < f.size := by
    have hpos := (List.getElem?_eq_some_iff.mp row).1
    simp only [Document.registry,List.length_append,List.length_singleton] at hpos
    unfold Document.size
    omega
  let p := f.producerRow
  let q := f.consumerRow
  let rr := receiverType p
  let ii := itemType p
  let arg := argumentSlot f
  let a := I118.address f.size c.releaseRoot .parent
  let l := I118.address f.size c.releaseRoot .first
  let r := I118.address f.size c.releaseRoot .second
  let stem : Assignment := [(rr,.singletonList x.seed),(ii,.nominal x.seed)]
  let applied : Assignment := stem ++ [(l,.nominal x.leftOut),(r,.nominal x.rightOut),
    (a,.nominal x.rootOut)]
  let solved : Assignment := (arg,.nominal x.rootOut) :: applied
  have ar (s : I118.SiteIndex) : arg < I118.address f.size c.releaseRoot s := by
    have b := I118.addresses_are_fresh hi s
    unfold arg argumentSlot Document.consumerRow Document.producerRow Document.recRow returned
    change 4*(f.decls.length+3) ≤ I118.address f.size c.releaseRoot s at b
    omega
  have rp : rr < arg := by
    unfold rr p arg argumentSlot Document.consumerRow receiverType returned
    omega
  have ip : ii < arg := by
    unfold ii p arg argumentSlot Document.consumerRow itemType returned
    omega
  have ra : rr ≠ a := by
    exact Nat.ne_of_lt (Nat.lt_trans rp (ar .parent))
  have ia : ii ≠ a := by
    exact Nat.ne_of_lt (Nat.lt_trans ip (ar .parent))
  have la : l ≠ a := by
    intro e
    have f' := (I118.reservation_is_injective hi hi e).2
    cases f'
  have wa : r ≠ a := by
    intro e
    have f' := (I118.reservation_is_injective hi hi e).2
    cases f'
  have old : known stem arg = none := by
    simp [known,stem,List.find?,beq_false_of_ne (Nat.ne_of_lt rp),beq_false_of_ne (Nat.ne_of_lt ip)]
  have lArg : l ≠ arg := Ne.symm (Nat.ne_of_lt (ar .first))
  have rArg : r ≠ arg := Ne.symm (Nat.ne_of_lt (ar .second))
  have aArg : a ≠ arg := Ne.symm (Nat.ne_of_lt (ar .parent))
  have absent : known applied arg = none := by
    simp [known,applied,stem,List.find?,beq_false_of_ne (Nat.ne_of_lt rp),
      beq_false_of_ne (Nat.ne_of_lt ip),beq_false_of_ne lArg,beq_false_of_ne rArg,beq_false_of_ne aArg]
  have has : known applied a = some (.nominal x.rootOut) := by
    simp [known,applied,stem,List.find?,beq_false_of_ne ra,beq_false_of_ne ia,
      beq_false_of_ne la,beq_false_of_ne wa]
  have solve : solveSingleGround applied ⟨a,arg,.equal⟩ = some solved := by
    simp [solveSingleGround,absent,has,solved]
  have new : known solved arg = some (.nominal x.rootOut) := by simp [known,solved,List.find?]
  have enumAt : f.registry[x.rootOut]? = some (.enum x.outName x.outTag) := h.ctorEnum.1
  have enumPick := (enum_lookup_matches_authored_position623 _ _ _ _).mpr h.ctorEnum
  show (releaseRead f (expectedRelease f c x)) = _
  unfold releaseRead
  dsimp only [expectedRelease]
  change (do
    let solved' ← solveSingleGround applied ⟨a,arg,.equal⟩
    let .nominal read ← known solved' arg | none
    let .enum name tag ← f.registry[read]? | none
    let (annPos,annTag) ← enumOf f.registry f.recursion.annotation
    if (read,tag) != (annPos,annTag) || name != f.recursion.annotation then none else
      some ⟨⟨⟨f.producerRow,c.releaseRoot⟩,a,f.useSite,1⟩,known stem arg,read,⟨a,arg,.equal⟩,1⟩)
    = (if f.recursion.annotation = x.outName then some (expectedRead f c x) else none)
  by_cases typed : f.recursion.annotation = x.outName
  · simp only [solve,new,enumAt,typed,enumPick,old,Option.bind_eq_bind,Option.bind_some,
      bne_self_eq_false,Bool.or_self,expectedRead,a,arg,ite_true]
    rfl
  · have bad : (x.outName != f.recursion.annotation) = true := by
      simp [bne,beq_false_of_ne (Ne.symm typed)]
    simp only [solve,new,enumAt,Option.bind_eq_bind,Option.bind_some,typed,ite_false,bad]
    cases enumOf f.registry f.recursion.annotation with
    | none => rfl
    | some value =>
      rcases value with ⟨i,t⟩
      simp

theorem actual_release_read_refreshes_the_written_argument {f : Document} {c : Report}
    {x : ProducerOrigin} (h : AuthoredProducer f c x) (typed : f.recursion.annotation = x.outName) :
    releaseRead f (expectedRelease f c x) = some (expectedRead f c x) := by
  simp only [released_value_controls_the_actual_recursion_argument h,typed,ite_true]

end Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I121
