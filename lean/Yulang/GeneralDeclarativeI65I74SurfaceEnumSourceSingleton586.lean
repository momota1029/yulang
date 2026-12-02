import Yulang.GeneralDeclarativeI65I74SurfaceEnumRootRosterGoal586

/-! A singleton source item follows from the actual defined enum and
syntactic uniqueness of type names, not from solving the role. -/
namespace Yulang.GeneralDeclarativeI65.I72.SurfaceA1Goal570.S1.S2.S3.NominalWhere579.Snapshot581
namespace EnumRoster586

private theorem filterMap_single_ordinal {α β : Type} {xs : List α} {a : α} {b : β}
    {f : α → Option β}
    (unique : xs.Nodup) (atA : a ∈ xs) (on : f a = some b)
    (only : ∀ x ∈ xs, f x ≠ none → x = a) :
    xs.filterMap f = [b] := by
  induction xs with
  | nil => contradiction
  | cons x tail ih =>
    obtain ⟨head,ts⟩ := List.nodup_cons.mp unique
    rcases List.mem_cons.mp atA with found | ht
    · subst x
      have empty : tail.filterMap f = [] := List.filterMap_eq_nil_iff.mpr (by
        intro y hy
        exact Classical.byContradiction (fun ny =>
          head ((only y (List.mem_cons_of_mem _ hy) ny) ▸ hy)))
      simp [on,empty]
    · have away : x ≠ a := fun q => head (q.symm ▸ ht)
      have skip : f x = none := Classical.byContradiction (fun v => away (only x List.mem_cons_self v))
      have tailGo := ih ts ht (fun y h => only y (List.mem_cons_of_mem _ h))
      simp [skip,tailGo]

theorem actual_written_enum_is_the_unique_original_source_item
    {f : File} {idx : Nat} {name tag : String} (sc : SyntaxScope f)
    (loc : EnumAt f idx name tag) :
    sourceItems f (.variant name tag) = [.inl idx] := by
  obtain ⟨s,atS,entry⟩ := Raw576.original_get_row loc
  let choose : Located Statement × Nat → Option (Nat ⊕ Nat) := fun x =>
    match x.1.value with
    | .enum n m => if n = name ∧ m = tag then some (.inl x.2) else none
    | _ => none
  have formula : sourceItems f (.variant name tag) = f.statements.zipIdx.filterMap choose := by
    unfold sourceItems
    congr 1
    funext x
    obtain ⟨a,j⟩ := x
    cases e : a.value <;> simp [choose,e]
  rw [formula]
  have idxDistinct : (f.statements.zipIdx.map Prod.snd).Nodup := by
    rw [List.zipIdx_map_snd]
    exact List.nodup_range' _
  have rowDistinct : f.statements.zipIdx.Nodup :=
    (List.pairwise_map.mp idxDistinct).imp (fun bad same => bad (congrArg Prod.snd same))
  have address : (s,idx) ∈ f.statements.zipIdx := List.mem_zipIdx_iff_getElem?.mpr atS
  apply filterMap_single_ordinal rowDistinct address (by simp [choose,entry])
  intro v mem yes
  obtain ⟨vv,j⟩ := v
  have found := List.mem_zipIdx_iff_getElem?.mp mem
  cases t : vv.value <;> simp [choose,t] at yes
  case enum n m =>
    obtain ⟨hn,hm⟩ := yes
    have present : EnumAt f j name tag := by simp [EnumAt,atStmt,found,t,hn,hm]
    have same := Coherence576.written_enum_owner_unique sc present loc
    subst j
    have first : vv = s := Option.some.inj (found.symm.trans atS)
    subst vv
    rfl

end EnumRoster586
end Yulang.GeneralDeclarativeI65.I72.SurfaceA1Goal570.S1.S2.S3.NominalWhere579.Snapshot581
