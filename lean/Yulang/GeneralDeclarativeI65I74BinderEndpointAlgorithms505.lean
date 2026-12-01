import Yulang.GeneralDeclarativeI65I74NativeCaptureEnumeration504

namespace Yulang.GeneralDeclarativeI65.I72.SourceSupport502
open GeneralDeclarativeI65 (Binding ValueBind RowBind)
open GeneralDeclarativeWhere319 (Capture)
open G06Scope498

def checkLeafCapture505 (s : GeneralDeclarativeI65.State) (c : Capture) : Binding → Bool
  | .value _ lo hi => g06ValueBinding499 s c lo hi
  | .row _ lo hi => g06RowBinding499 s c lo hi

theorem checkLeafCapture505_exact (s : GeneralDeclarativeI65.State) (c : Capture) (b : Binding) :
    checkLeafCapture505 s c b = true ↔ Binding.Source s (fun _ => c) b := by
  cases b
  · exact g06_native_value_has_exact_four_ordinary_atoms499 ..
  · exact g06_native_row_has_exact_four_ordinary_atoms499 ..

theorem original_binding_depends_only_on_its_own_capture505
    {s : GeneralDeclarativeI65.State} (b : Binding) {c d : Nat → Capture}
    (eq : c (nativeBindingName504 b) = d (nativeBindingName504 b)) :
    Binding.Source s c b ↔ Binding.Source s d b := by
  cases b <;> simp only [nativeBindingName504] at eq
  · simp only [Binding.Source,eq]
  · simp only [Binding.Source,eq]

theorem source_binding_uses_only_its_lower_and_upper_names505
    {s : GeneralDeclarativeI65.State} (b : Binding) {c d : Nat → Capture}
    (lo : (c (nativeBindingName504 b)).lower = (d (nativeBindingName504 b)).lower)
    (hi : (c (nativeBindingName504 b)).upper = (d (nativeBindingName504 b)).upper) :
    Binding.Source s c b ↔ Binding.Source s d b := by
  cases b with
  | value n l h =>
    change ValueBind s (c n) l h ↔ ValueBind s (d n) l h
    change (c n).lower = (d n).lower at lo
    change (c n).upper = (d n).upper at hi
    constructor
    · intro a
      exact ⟨by simpa only [lo] using a.1, by simpa only [lo] using a.2,
        by simpa only [hi] using a.3, by simpa only [hi] using a.4⟩
    · intro a
      exact ⟨by simpa only [←lo] using a.1, by simpa only [←lo] using a.2,
        by simpa only [←hi] using a.3, by simpa only [←hi] using a.4⟩
  | row n l h =>
    change RowBind s (c n) l h ↔ RowBind s (d n) l h
    change (c n).lower = (d n).lower at lo
    change (c n).upper = (d n).upper at hi
    constructor
    · intro a
      exact ⟨by simpa only [lo] using a.1, by simpa only [lo] using a.2,
        by simpa only [hi] using a.3, by simpa only [hi] using a.4⟩
    · intro a
      exact ⟨by simpa only [←lo] using a.1, by simpa only [←lo] using a.2,
        by simpa only [←hi] using a.3, by simpa only [←hi] using a.4⟩

private theorem actual_leaf_has_labeled_bounds505 {s : GeneralDeclarativeI65.State}
    {c : Nat → Capture} (b : Binding) (src : Binding.Source s c b) :
    (c (nativeBindingName504 b)).lower ∈ nativeBoundKeys504 s ∧
      (c (nativeBindingName504 b)).upper ∈ nativeBoundKeys504 s := by
  cases b with
  | value n lo hi =>
    change ValueBind s (c n) lo hi at src
    exact ⟨List.mem_cons_of_mem _ (List.mem_filterMap.mpr ⟨_,src.1,rfl⟩),
      List.mem_cons_of_mem _ (List.mem_filterMap.mpr ⟨_,src.3,rfl⟩)⟩
  | row n lo hi =>
    change RowBind s (c n) lo hi at src
    exact ⟨List.mem_cons_of_mem _ (List.mem_filterMap.mpr ⟨_,src.1,rfl⟩),
      List.mem_cons_of_mem _ (List.mem_filterMap.mpr ⟨_,src.3,rfl⟩)⟩

/-- In a finite list of actual obligations, each binder is tested independently
of the other binders, but all leaves of the same binder are tested together. -/
def checkOneBinderCapture505 (s : GeneralDeclarativeI65.State) (leaves : List Binding)
    (n : Nat) (c : Capture) : Bool :=
  leaves.all fun b => if nativeBindingName504 b = n then checkLeafCapture505 s c b else true

theorem checkOneBinderCapture505_exact (s : GeneralDeclarativeI65.State) (leaves : List Binding)
    (n : Nat) (c : Capture) :
    checkOneBinderCapture505 s leaves n c = true ↔
      ∀ b ∈ leaves, nativeBindingName504 b = n → Binding.Source s (fun _ => c) b := by
  simp only [checkOneBinderCapture505,List.all_eq_true]
  constructor
  · intro h b present name
    exact (checkLeafCapture505_exact s c b).mp (by simpa [name] using h b present)
  · intro h b present
    split
    · rename_i eq
      exact (checkLeafCapture505_exact s c b).mpr (h b present eq)
    · rfl

def checkBinderLocalCapture505 (s : GeneralDeclarativeI65.State) (leaves : List Binding) : Bool :=
  (leaves.map nativeBindingName504).eraseDups.all fun n =>
    (nativeCaptureOptions504 s).any (checkOneBinderCapture505 s leaves n)

theorem check_binder_local_capture_is_exact_on_every_ordered_leaf_list505
    (s : GeneralDeclarativeI65.State) (leaves : List Binding) :
    checkBinderLocalCapture505 s leaves = true ↔
      ∃ c, ∀ b ∈ leaves, Binding.Source s c b := by
  simp only [checkBinderLocalCapture505,List.all_eq_true,List.mem_eraseDups,List.any_eq_true,
    checkOneBinderCapture505_exact]
  constructor
  · intro h
    classical
    let c : Nat → Capture := fun n =>
      if hn : n ∈ leaves.map nativeBindingName504 then Classical.choose (h n hn)
      else ⟨0,0,0⟩
    refine ⟨c,?_⟩
    intro b bmem
    let n := nativeBindingName504 b
    have hn : n ∈ leaves.map nativeBindingName504 := List.mem_map.mpr ⟨b,bmem,rfl⟩
    have cert := (Classical.choose_spec (h n hn)).2 b bmem rfl
    exact (original_binding_depends_only_on_its_own_capture505 (s:=s) b (c:=c)
      (d:=fun _ => Classical.choose (h n hn)) (show c n =
        Classical.choose (h n hn) by dsimp only [c]; exact dite_eq_left hn)).mpr cert
  · rintro ⟨c,sources⟩ n hn
    let choice : Capture := ⟨(c n).lower,0,(c n).upper⟩
    obtain ⟨b,mem,eq⟩ := List.mem_map.mp hn
    have keys := actual_leaf_has_labeled_bounds505 b (sources b mem)
    rw [eq] at keys
    have listed : choice ∈ nativeCaptureOptions504 s :=
      List.mem_flatMap.mpr ⟨(c n).lower,keys.1,List.mem_map.mpr ⟨(c n).upper,keys.2,rfl⟩⟩
    refine ⟨choice,listed,?_⟩
    intro leaf used name
    exact (source_binding_uses_only_its_lower_and_upper_names505 (s:=s) leaf
      (c:=c) (d:=fun _ => choice)
      (by simp [name,choice]) (by simp [name,choice])).mp (sources leaf used)

end Yulang.GeneralDeclarativeI65.I72.SourceSupport502


namespace Yulang.GeneralDeclarativeI65.I72.SourceSupport502
open GeneralDeclarativeI65 (Binding)
open GeneralDeclarativeWhere319 (Capture)
open PresenceNormalForm (Atom)
open G06Scope498

/-- One end of one literal source leaf. Ends never consult the center,
and a row and value leaf still use their distinct original atom kinds. -/
def checkLeafEnd505 (s : GeneralDeclarativeI65.State) (upper : Bool) (n : Nat) : Binding → Bool
  | .value _ lo hi =>
    let t := if upper then hi else lo
    decide ((Atom.tyLe t (.var n) : Atom Nat) ∈ s.current.ordinary.normal.ordinary ∧
      (Atom.tyLe (.var n) t : Atom Nat) ∈ s.current.ordinary.normal.ordinary)
  | .row _ lo hi =>
    let t := if upper then hi else lo
    decide ((Atom.rowLe t (.var n) : Atom Nat) ∈ s.current.ordinary.normal.ordinary ∧
      (Atom.rowLe (.var n) t : Atom Nat) ∈ s.current.ordinary.normal.ordinary)

theorem check_leaf_capture_splits_into_its_two_original_directions505
    (s : GeneralDeclarativeI65.State) (c : Capture) (b : Binding) :
    checkLeafCapture505 s c b =
      (checkLeafEnd505 s false c.lower b && checkLeafEnd505 s true c.upper b) := by
  apply Bool.eq_iff_iff.mpr
  cases b <;> simp [checkLeafCapture505,checkLeafEnd505,g06ValueBinding499,g06RowBinding499,and_assoc]

def checkOneBinderEnd505 (s : GeneralDeclarativeI65.State) (leaves : List Binding)
    (upper : Bool) (binder key : Nat) : Bool :=
  leaves.all fun b => if nativeBindingName504 b = binder then checkLeafEnd505 s upper key b else true

theorem a_binder_group_shares_a_single_key_at_each_end505
    (s : GeneralDeclarativeI65.State) (leaves : List Binding) (n : Nat) (c : Capture) :
    checkOneBinderCapture505 s leaves n c =
      (checkOneBinderEnd505 s leaves false n c.lower && checkOneBinderEnd505 s leaves true n c.upper) := by
  apply Bool.eq_iff_iff.mpr
  simp only [checkOneBinderCapture505,checkOneBinderEnd505,List.all_eq_true,Bool.and_eq_true_iff]
  constructor
  · intro both
    constructor <;> intro b seen <;> by_cases h : nativeBindingName504 b = n
    · have ok := both b seen
      rw [ite_eq_left h,check_leaf_capture_splits_into_its_two_original_directions505] at ok
      simpa only [ite_eq_left h] using (Bool.and_eq_true_iff.mp ok).1
    · simp [h]
    · have ok := both b seen
      rw [ite_eq_left h,check_leaf_capture_splits_into_its_two_original_directions505] at ok
      simpa only [ite_eq_left h] using (Bool.and_eq_true_iff.mp ok).2
    · simp [h]
  · rintro ⟨left,right⟩ b seen
    by_cases h : nativeBindingName504 b = n
    · rw [ite_eq_left h,check_leaf_capture_splits_into_its_two_original_directions505,Bool.and_eq_true_iff]
      exact ⟨by simpa only [ite_eq_left h] using left b seen,by simpa only [ite_eq_left h] using right b seen⟩
    · simp [h]

theorem search_lower_and_upper_keys_is_exact_for_the_same_binder505
    (s : GeneralDeclarativeI65.State) (leaves : List Binding) (binder : Nat) :
    (nativeCaptureOptions504 s).any (checkOneBinderCapture505 s leaves binder) =
      ((nativeBoundKeys504 s).any (checkOneBinderEnd505 s leaves false binder) &&
       (nativeBoundKeys504 s).any (checkOneBinderEnd505 s leaves true binder)) := by
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.and_eq_true_iff,List.any_eq_true]
  constructor
  · rintro ⟨c,seen,ok⟩
    obtain ⟨l,hl,casesHi⟩ := List.mem_flatMap.mp seen
    obtain ⟨u,hu,rfl⟩ := List.mem_map.mp casesHi
    rw [a_binder_group_shares_a_single_key_at_each_end505,Bool.and_eq_true_iff] at ok
    exact ⟨⟨l,hl,ok.1⟩,⟨u,hu,ok.2⟩⟩
  · rintro ⟨⟨l,hl,goodL⟩,⟨u,hu,goodU⟩⟩
    refine ⟨⟨l,0,u⟩,List.mem_flatMap.mpr ⟨l,hl,List.mem_map.mpr ⟨u,hu,rfl⟩⟩,?_⟩
    rw [a_binder_group_shares_a_single_key_at_each_end505,Bool.and_eq_true_iff]
    exact ⟨goodL,goodU⟩

/-- At the collected-leaf level there is no product over binders, and
each group searches a list of lower and of upper keys, not their pairs. -/
def checkBinderEndpointCapture505 (s : GeneralDeclarativeI65.State) (leaves : List Binding) : Bool :=
  (leaves.map nativeBindingName504).eraseDups.all fun n =>
    (nativeBoundKeys504 s).any (checkOneBinderEnd505 s leaves false n) &&
    (nativeBoundKeys504 s).any (checkOneBinderEnd505 s leaves true n)

theorem binder_endpoint_search_equals_the_paired_search505
    (s : GeneralDeclarativeI65.State) (leaves : List Binding) :
    checkBinderEndpointCapture505 s leaves = checkBinderLocalCapture505 s leaves := by
  unfold checkBinderEndpointCapture505 checkBinderLocalCapture505
  simp only [search_lower_and_upper_keys_is_exact_for_the_same_binder505]

theorem binder_endpoint_search_is_exact_for_every_ordered_leaf_list505
    (s : GeneralDeclarativeI65.State) (leaves : List Binding) :
    checkBinderEndpointCapture505 s leaves = true ↔
      ∃ c, ∀ b ∈ leaves, Binding.Source s c b := by
  rw [binder_endpoint_search_equals_the_paired_search505,check_binder_local_capture_is_exact_on_every_ordered_leaf_list505]

end Yulang.GeneralDeclarativeI65.I72.SourceSupport502
