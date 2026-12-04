import Yulang.GeneralDeclarativeI65I74SurfaceA2I123Produce629

set_option linter.unusedSimpArgs false
namespace Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123
open SurfaceA1Goal570 (receiverType itemType returned)

private theorem lookup_app (l r : Assignment) (j : Nat) :
    known (l ++ r) j = ((known l j).or (known r j)) := by
  induction l with
  | nil => rfl
  | cons k ks ih =>
    unfold known at *
    simp only [List.cons_append,List.find?]
    split <;> simp_all

def expectedRead (f : Source) (x : ProducerOrigin) : I121.FreshRead :=
  let src := I118.address f.size x.root .parent
  ⟨⟨⟨f.producerRow,x.root⟩,src,useSite f,1⟩,none,x.outputEnum,
    ⟨src,returned f.consumerRow,.equal⟩,1⟩

theorem read_shape {f : Source} {p : ProjectionAt} {x : ProducerOrigin}
    {b : GroundRelease} (h : ProducerWritten f p x) (hw : ExactRelease f x b) :
    read f b = if f.recursion.annotation = x.outputName then some (expectedRead f x) else none := by
  have row : f.decls[x.root]? = some (.impl x.impl) := h.2.2.2.1
  have ni : x.root < f.size := by
    have bd := (List.getElem?_eq_some_iff.mp row).choose
    simp only [Source.size,Source.recRow]
    omega
  let rd := returned f.consumerRow
  let si := receiverType f.producerRow
  let ti := itemType f.producerRow
  let pa := I118.address f.size x.root .parent
  let aa := I118.address f.size x.root .first
  let ab := I118.address f.size x.root .second
  let stem : Assignment := [(si,.singletonList x.seed),(ti,.nominal x.seed)]
  let aux : Assignment := (ExtraWrites x).map fun w => (w.address,w.value)
  let ground : Assignment := [(aa,.nominal x.left.ty.enumRow),(ab,.nominal x.right.ty.enumRow),
    (pa,.nominal x.outputEnum)]
  let applied := stem ++ aux ++ ground
  have ord (s : I118.SiteIndex) : rd < I118.address f.size x.root s := by
    have bv := I118.addresses_are_fresh ni s
    unfold rd returned Source.consumerRow Source.size Source.recRow at *
    omega
  have siRd : si < rd := by
    unfold rd si receiverType Source.producerRow Source.consumerRow returned
    omega
  have tiRd : ti < rd := by
    unfold rd ti itemType Source.producerRow Source.consumerRow returned
    omega
  have paBound : pa < 7*f.size := by
    change 4*f.size + 2*x.root < 7*f.size
    omega
  have aaPa : aa ≠ pa := by
    intro eq
    have z := (I118.reservation_is_injective ni ni eq).2
    cases z
  have abPa : ab ≠ pa := by
    intro eq
    have z := (I118.reservation_is_injective ni ni eq).2
    cases z
  have noAux (j : Nat) (hj : j < 7*f.size) : known aux j = none := by
    have hp : ProducerProjectionWritten f p x := by
      obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,last⟩ := h
      exact last
    cases q : x.projected with
    | none => simp [aux,ExtraWrites,q,known]
    | some qr =>
      rw [ProducerProjectionWritten,q] at hp
      obtain ⟨ow,_,_,_,_,hs,_⟩ := hp
      obtain ⟨_,k,w,ri,_,_,_,hx⟩ := hs
      obtain ⟨_,_,_,_,_,_,a,b,_⟩ := hx
      have uu : j < qr.generated := by rw [a,ow]; omega
      have vv : j < qr.outputSlot := by rw [b,ow]; omega
      simp [aux,ExtraWrites,q,known,List.find?,beq_false_of_ne (Ne.symm (Nat.ne_of_lt uu)),
        beq_false_of_ne (Ne.symm (Nat.ne_of_lt vv))]
  have stemRd : known stem rd = none := by
    simp [known,stem,List.find?,beq_false_of_ne (Nat.ne_of_lt siRd),
      beq_false_of_ne (Nat.ne_of_lt tiRd)]
  have e1 : si ≠ pa := Nat.ne_of_lt (Nat.lt_trans siRd (ord .parent))
  have e2 : ti ≠ pa := Nat.ne_of_lt (Nat.lt_trans tiRd (ord .parent))
  have e3 : aa ≠ rd := Ne.symm (Nat.ne_of_lt (ord .first))
  have e4 : ab ≠ rd := Ne.symm (Nat.ne_of_lt (ord .second))
  have e5 : pa ≠ rd := Ne.symm (Nat.ne_of_lt (ord .parent))
  have stemPa : known stem pa = none := by
    simp [known,stem,List.find?,beq_false_of_ne e1,beq_false_of_ne e2]
  have groundRd : known ground rd = none := by
    simp [known,ground,List.find?,beq_false_of_ne e3,beq_false_of_ne e4,beq_false_of_ne e5]
  have groundPa : known ground pa = some (.nominal x.outputEnum) := by
    simp [known,ground,List.find?,beq_false_of_ne aaPa,beq_false_of_ne abPa]
  have absent : known applied rd = none := by
    simp [applied,lookup_app,stemRd,groundRd,noAux rd (Nat.lt_trans (ord .parent) paBound)]
  have value : known applied pa = some (.nominal x.outputEnum) := by
    simp [applied,lookup_app,stemPa,groundPa,noAux pa paBound]
  have run : solveSingleGround applied ⟨pa,rd,.equal⟩ =
      some ((rd,.nominal x.outputEnum)::applied) := by
    simp [solveSingleGround,absent,value]
  have val : known ((rd,.nominal x.outputEnum)::applied) rd = some (.nominal x.outputEnum) := by
    simp [known,List.find?]
  obtain ⟨base,_,_,seed,_,_,_,_,_,writes,iss,done,_,extra⟩ := hw
  unfold read
  simp only [done,Bool.not_true,Bool.false_eq_true,ite_false,base,seed,writes,iss,extra,
    List.map_cons,List.map_nil]
  change (do
    let solved ← solveSingleGround applied ⟨pa,rd,.equal⟩
    let .nominal i ← known solved rd | none
    let (ann,_) ← getEnum f f.recursion.annotation
    if i != ann then none else
      some (I121.FreshRead.mk ⟨⟨f.producerRow,x.root⟩,pa,useSite f,1⟩ (known stem rd) i ⟨pa,rd,.equal⟩ 1)) = _
  have ee : EnumWritten f x.outputName x.outputTag x.outputEnum := by
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,he,_⟩ := h
    exact he
  by_cases typed : f.recursion.annotation = x.outputName
  · have e := (enum_lookup_iff f x.outputName x.outputTag x.outputEnum).mpr ee
    simp [run,val,typed,e,stemRd,expectedRead,pa,rd]
  · cases look : getEnum f f.recursion.annotation with
    | none => simp [run,val,look,typed]
    | some q =>
      obtain ⟨i,t⟩ := q
      have notSame : x.outputEnum ≠ i := by
        intro eq
        have w := ((enum_lookup_iff f f.recursion.annotation t i).mp look).1
        rw [←eq,ee.1] at w
        have z := Decl629.enum.inj (Option.some.inj w)
        exact typed z.1.symm
      simp [run,val,look,typed,notSame]

theorem expected_read_exact (f : Source) (x : ProducerOrigin) :
    ExactRead f x (expectedRead f x) :=
  ⟨rfl,rfl,rfl,rfl,rfl⟩

end Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123
