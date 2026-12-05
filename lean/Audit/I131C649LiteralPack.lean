import Lean
import Audit.I131C649LiteralLoads
namespace Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131
open I125Upper643
set_option maxRecDepth 6000
set_option maxHeartbeats 1200000
private def noBlock649 : Block := ⟨"",⟨"",0,0,0⟩⟩

private theorem elim_false649 (r : Option α) : r.elim false (fun _ => false) = false := by
  cases r <;> rfl

private theorem any_false649 (r : List α) : r.any (fun _ => false) = false := by
  induction r with
  | nil => rfl
  | cons a as ih => simpa only [List.any_cons,Bool.false_or] using ih

private theorem unchangedRoot649 (b : Block)
    (a : b.text.startsWith "our impl " = false)
    (d : b.text.startsWith "pub impl " = false)
    (m : b.text.startsWith "my impl " = false) :
    rootSourceBlock b = PackedBlock.literal b := by
  simp only [rootSourceBlock,readImplIntro,a,d,m,Bool.false_eq_true,ite_false]
  cases h : b.text.startsWith "impl " <;> simp [ImplSlice.packed,PackedBlock.literal]

private theorem literal_unframe_prefix649 (p t : String) :
    unframe (p ++ t) p "" = some t := by
  simp [unframe,stripListPrefix]

private theorem takeWhile_plus_drop649 (f : α → Bool) (ls : List α) :
    ls.takeWhile f ++ ls.drop (ls.takeWhile f).length = ls := by
  induction ls with
  | nil => rfl
  | cons x xs ih =>
    cases eq : f x with
    | false => simp [List.takeWhile,eq]
    | true => simpa [List.takeWhile,eq] using congrArg (x::·) ih

private theorem no_export_prefix649 (s : ScopeRows)
    (empty : s.childExports = [])
    (all : ∀ b ∈ s.rootDecls, rootSourceBlock b = PackedBlock.literal b) :
    ScopedPrefix s = s.rootDecls.map PackedBlock.literal := by
  unfold ScopedPrefix
  have eq : s.rootDecls.map rootSourceBlock = s.rootDecls.map PackedBlock.literal :=
    List.map_congr_left all
  rw [empty]
  simp [takeWhile_plus_drop649,eq]

private def nestedImpl1 : ImplSlice := ⟨.our, "impl Visit ({n: 'a}) rose:\n    our x.view y = \"選ぶ\"", 4, (nestedGoodBlocks649[0]?).getD noBlock649⟩
private def nestedImpl2 : ImplSlice := ⟨.our, "impl Visit ({n: ({m: 'a})}) azure:\n    our x.view y = \"別\"", 4, (nestedOtherBlocks649[0]?).getD noBlock649⟩
private def nestedRows649 : ScopeRows := ⟨(nestedRootBlocks649.drop 2).take 12, (nestedRootBlocks649[14]?).getD noBlock649,
  (nestedRootBlocks649[15]?).getD noBlock649, "my prepared = [seed::one].make_ready ()", "my finalized = ({n: loop prepared}).view (rose::one)", [], [nestedImpl1,nestedImpl2]⟩
private theorem nested_rows649 : ScopeRowsWritten nestedActual649 nestedRows649 := by
  let b1 := (nestedGoodBlocks649[0]?).getD noBlock649
  let b2 := (nestedOtherBlocks649[0]?).getD noBlock649
  have nf1 : b1.text.startsWith "pub enum " = false :=
    String.startsWith_string_eq_false_iff.mpr (by decide)
  have nf2 : b2.text.startsWith "pub enum " = false :=
    String.startsWith_string_eq_false_iff.mpr (by decide)
  have e1 : ChildExportsWritten nestedChild1 [] := by
    change Corresponds _ ([b1].filter _) []
    simp [nf1,Corresponds]
  have e2 : ChildExportsWritten nestedChild2 [] := by
    change Corresponds _ ([b2].filter _) []
    simp [nf2,Corresponds]
  have ii1 : b1.text.startsWith "our impl " = true :=
    String.startsWith_string_iff.mpr (by decide)
  have ii2 : b2.text.startsWith "our impl " = true :=
    String.startsWith_string_iff.mpr (by decide)
  have i1 : IntroWritten b1 nestedImpl1 := (intro_exact _ _).mp (by
    simp only [readImplIntro,ii1,ite_true]
    rw [show b1.text = "our " ++ nestedImpl1.spelling from rfl,literal_unframe_prefix649]
    rfl)
  have i2 : IntroWritten b2 nestedImpl2 := (intro_exact _ _).mp (by
    simp only [readImplIntro,ii2,ite_true]
    rw [show b2.text = "our " ++ nestedImpl2.spelling from rfl,literal_unframe_prefix649]
    rfl)
  refine ⟨rfl,rfl,⟨[[],[]],⟨e1,e2,trivial⟩,rfl⟩,?_⟩
  change Corresponds IntroWritten ([b1,b2].filter (fun b => !b.text.startsWith "pub enum "))
    [nestedImpl1,nestedImpl2]
  simp [nf1,nf2,Corresponds,i1,i2]

private theorem nested_conditions649 : ScopeConditions nestedActual649 authoredSite648 nestedRows649 := by
  refine ⟨rfl,rfl,rfl,rfl,List.nodup_nil,List.nodup_nil, ?_, ?_, ?_, ?_, ?_⟩
  · intro x hx; exact False.elim (List.not_mem_nil hx)
  · intro u hu; exact False.elim (List.not_mem_nil hu)
  · intro b hb; apply elim_false649
  · apply elim_false649
  · intro i h; change i ∈ [nestedImpl1,nestedImpl2] at h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl <;> exact ⟨by decide, any_false649 _⟩

def nestedPacked649 : PackedEntry :=
  let s := nestedRows649
  let bs := ScopedPrefix s ++ s.childImpls.map ImplSlice.packed ++ ScopedSuffix s
  ⟨bs,bs,(s.rootDecls.filterMap readImplIntro).map (·.block.origin) ++
    s.childImpls.map (·.block.origin),[],ScopedCall authoredSite648 s⟩
theorem nested_packed_result649 : packEntry nestedActual649 authoredSite648 = some nestedPacked649 := by
  apply (pack_entry_exact _ _ _).mpr
  exact ⟨nestedRows649, nested_rows649, nested_conditions649, rfl, rfl, rfl, rfl, rfl⟩

theorem nested_packed_text649 : nestedPacked649.blocks.map PackedBlock.text =
    Nested631.file.rows.map Row2.emit ++ [Nested631.file.recursion.emit,Nested631.file.producer.emit ++ "\n" ++ Nested631.file.consumer.emit] := by
  have h : ScopedPrefix nestedRows649 = nestedRows649.rootDecls.map PackedBlock.literal := by
    apply no_export_prefix649 _ rfl
    intro b hb
    change b ∈ [((nestedRootBlocks649[2]?).getD noBlock649),((nestedRootBlocks649[3]?).getD noBlock649),((nestedRootBlocks649[4]?).getD noBlock649),((nestedRootBlocks649[5]?).getD noBlock649),((nestedRootBlocks649[6]?).getD noBlock649),((nestedRootBlocks649[7]?).getD noBlock649),((nestedRootBlocks649[8]?).getD noBlock649),((nestedRootBlocks649[9]?).getD noBlock649),((nestedRootBlocks649[10]?).getD noBlock649),((nestedRootBlocks649[11]?).getD noBlock649),((nestedRootBlocks649[12]?).getD noBlock649),((nestedRootBlocks649[13]?).getD noBlock649)] at hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
      apply unchangedRoot649 <;> exact String.startsWith_string_eq_false_iff.mpr (by decide)
  change (ScopedPrefix nestedRows649 ++ nestedRows649.childImpls.map ImplSlice.packed ++
    ScopedSuffix nestedRows649).map PackedBlock.text = _
  rw [h]
  rfl

theorem nested_same_views649 : nestedPacked649.staticBlocks.map PackedBlock.text = nestedPacked649.blocks.map PackedBlock.text := by
  rfl

private def directImpl1 : ImplSlice := ⟨.our, "impl Visit rose ({n: 'a}):\n    our x.view y = \"選ぶ\"", 4, (directGoodBlocks649[0]?).getD noBlock649⟩
private def directImpl2 : ImplSlice := ⟨.our, "impl Visit ({n: ({m: 'a})}) azure:\n    our x.view y = \"別\"", 4, (directOtherBlocks649[0]?).getD noBlock649⟩
private def directRows649 : ScopeRows := ⟨(directRootBlocks649.drop 2).take 12, (directRootBlocks649[14]?).getD noBlock649,
  (directRootBlocks649[15]?).getD noBlock649, "my prepared = [seed::one].make_ready ()", "my finalized = (rose::one).view (loop prepared)", [], [directImpl1,directImpl2]⟩
private theorem direct_rows649 : ScopeRowsWritten directActual649 directRows649 := by
  let b1 := (directGoodBlocks649[0]?).getD noBlock649
  let b2 := (directOtherBlocks649[0]?).getD noBlock649
  have nf1 : b1.text.startsWith "pub enum " = false :=
    String.startsWith_string_eq_false_iff.mpr (by decide)
  have nf2 : b2.text.startsWith "pub enum " = false :=
    String.startsWith_string_eq_false_iff.mpr (by decide)
  have e1 : ChildExportsWritten directChild1 [] := by
    change Corresponds _ ([b1].filter _) []
    simp [nf1,Corresponds]
  have e2 : ChildExportsWritten directChild2 [] := by
    change Corresponds _ ([b2].filter _) []
    simp [nf2,Corresponds]
  have ii1 : b1.text.startsWith "our impl " = true :=
    String.startsWith_string_iff.mpr (by decide)
  have ii2 : b2.text.startsWith "our impl " = true :=
    String.startsWith_string_iff.mpr (by decide)
  have i1 : IntroWritten b1 directImpl1 := (intro_exact _ _).mp (by
    simp only [readImplIntro,ii1,ite_true]
    rw [show b1.text = "our " ++ directImpl1.spelling from rfl,literal_unframe_prefix649]
    rfl)
  have i2 : IntroWritten b2 directImpl2 := (intro_exact _ _).mp (by
    simp only [readImplIntro,ii2,ite_true]
    rw [show b2.text = "our " ++ directImpl2.spelling from rfl,literal_unframe_prefix649]
    rfl)
  refine ⟨rfl,rfl,⟨[[],[]],⟨e1,e2,trivial⟩,rfl⟩,?_⟩
  change Corresponds IntroWritten ([b1,b2].filter (fun b => !b.text.startsWith "pub enum "))
    [directImpl1,directImpl2]
  simp [nf1,nf2,Corresponds,i1,i2]

private theorem direct_conditions649 : ScopeConditions directActual649 authoredSite648 directRows649 := by
  refine ⟨rfl,rfl,rfl,rfl,List.nodup_nil,List.nodup_nil, ?_, ?_, ?_, ?_, ?_⟩
  · intro x hx; exact False.elim (List.not_mem_nil hx)
  · intro u hu; exact False.elim (List.not_mem_nil hu)
  · intro b hb; apply elim_false649
  · apply elim_false649
  · intro i h; change i ∈ [directImpl1,directImpl2] at h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl <;> exact ⟨by decide, any_false649 _⟩

def directPacked649 : PackedEntry :=
  let s := directRows649
  let bs := ScopedPrefix s ++ s.childImpls.map ImplSlice.packed ++ ScopedSuffix s
  ⟨bs,bs,(s.rootDecls.filterMap readImplIntro).map (·.block.origin) ++
    s.childImpls.map (·.block.origin),[],ScopedCall authoredSite648 s⟩
theorem direct_packed_result649 : packEntry directActual649 authoredSite648 = some directPacked649 := by
  apply (pack_entry_exact _ _ _).mpr
  exact ⟨directRows649, direct_rows649, direct_conditions649, rfl, rfl, rfl, rfl, rfl⟩

theorem direct_packed_text649 : directPacked649.blocks.map PackedBlock.text =
    directRight635.rows.map Row2.emit ++ [directRight635.recursion.emit,directRight635.producer.emit ++ "\n" ++ directRight635.consumer.emit] := by
  have h : ScopedPrefix directRows649 = directRows649.rootDecls.map PackedBlock.literal := by
    apply no_export_prefix649 _ rfl
    intro b hb
    change b ∈ [((directRootBlocks649[2]?).getD noBlock649),((directRootBlocks649[3]?).getD noBlock649),((directRootBlocks649[4]?).getD noBlock649),((directRootBlocks649[5]?).getD noBlock649),((directRootBlocks649[6]?).getD noBlock649),((directRootBlocks649[7]?).getD noBlock649),((directRootBlocks649[8]?).getD noBlock649),((directRootBlocks649[9]?).getD noBlock649),((directRootBlocks649[10]?).getD noBlock649),((directRootBlocks649[11]?).getD noBlock649),((directRootBlocks649[12]?).getD noBlock649),((directRootBlocks649[13]?).getD noBlock649)] at hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
      apply unchangedRoot649 <;> exact String.startsWith_string_eq_false_iff.mpr (by decide)
  change (ScopedPrefix directRows649 ++ directRows649.childImpls.map ImplSlice.packed ++
    ScopedSuffix directRows649).map PackedBlock.text = _
  rw [h]
  rfl

theorem direct_same_views649 : directPacked649.staticBlocks.map PackedBlock.text = directPacked649.blocks.map PackedBlock.text := by
  rfl

end Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131
