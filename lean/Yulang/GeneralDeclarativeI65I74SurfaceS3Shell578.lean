import Yulang.GeneralDeclarativeI65I74SurfaceS3Registry578
import Yulang.GeneralDeclarativeI65I74SurfaceS3Raw578

/-! Executable S3a assembly and proof at the exact C577 boundary.
No root choice, resolved child arguments, or authored ledger is used. -/
namespace Yulang.GeneralDeclarativeI65.I72.SurfaceA1Goal570.S1.S2.S3.Shell578
open GeneralDeclarationPatterns (ParameterKind)
open GeneralSourceMetadataRoles291 (RoleRow)
open GeneralSourceMetadataBundle291 (SourceBundle)
open GeneralDeclarativeWitnessDeclaredState357 (Current)
open PreparedDeclarations463 (CheckedTable)
open GD1FixedGoal557 (verifyPositive558 verify_positive_exact558)
open Registry578 (Row)

def constructorRow (x : Nat × List ParameterKind) : GeneralSourceMetadataRows291.Row :=
  ⟨x.1,some ⟨x.2,x.1⟩,.unclassified⟩

def roleRow (k : Nat) : RoleRow :=
  ⟨k,1,[],fun _ _ h => False.elim (List.not_mem_nil h)⟩

def writtenBundle (f : File) (rows : List Row) : SourceBundle :=
  let source : GeneralSourceMetadataRows291.Source := ⟨.absent,(originalConstructorShapes f).map constructorRow⟩
  ⟨source,source,⟨0,(originalRoleKeys f).map roleRow⟩,rows.map (·.declaration)⟩

theorem written_bundle_metadata (f : File) (rows : List Row) : ExactMetadata f (writtenBundle f rows) := by
  refine ⟨rfl,rfl,?_,?_,?_,?_,rfl⟩
  · simp only [writtenBundle,List.map_map]
    rfl
  · intro r hr
    obtain ⟨a,_,rfl⟩ := List.mem_map.mp hr
    rfl
  · simp only [writtenBundle,List.map_map]
    exact List.map_id _
  · intro r hr
    obtain ⟨k,_,rfl⟩ := List.mem_map.mp hr
    exact ⟨rfl,rfl⟩

def receipt (b : SourceBundle) (x : Row × Nat) : RegistryReceipt :=
  let (row,i) := x
  ⟨row.source,row.declaration,row.rhs,row.prereq,
    verifyPositive558 b row.declaration (canonicalWire i row.declaration)⟩

def whereRow (x : Row × Nat) : Option WhereSeed :=
  let (row,i) := x
  row.child.map (fun (span,child) => ⟨i,row.source,span,child,key row.source⟩)

def stage (f : File) (q : Nat) (c : Call) (p : TypedPrefix) (rows : List Row) : Stage :=
  let b := writtenBundle f rows
  ⟨b,rows.zipIdx.map (receipt b),rows.zipIdx.filterMap whereRow,Raw578.seeds f q c,p.intervals⟩

theorem registry_lookup {rows : List Row} {b : SourceBundle} {i : Nat} {r : RegistryReceipt}
    (hr : (rows.zipIdx.map (receipt b))[i]? = some r) :
    ∃ a, rows[i]? = some a ∧ r = receipt b (a,i) := by
  simp only [List.getElem?_map,List.getElem?_zipIdx,Nat.zero_add] at hr
  cases e : rows[i]? with
  | none => simp [e] at hr
  | some a => exact ⟨a,rfl,by simpa [e,eq_comm] using hr⟩

theorem registry_reads_written_rows {f : File} {rows : List Row} {b : SourceBundle}
    (h : Registry578.rowsOf f = some rows) {i : Nat} {r : RegistryReceipt}
    (hr : (rows.zipIdx.map (receipt b))[i]? = some r) : OriginalRegistryReceipt f i r := by
  obtain ⟨a,loc,e⟩ := registry_lookup hr
  obtain ⟨d,j,src,matchRow⟩ := (Registry578.ordered_rows_exact h).2 i a loc
  subst r
  refine ⟨d,?_,?_,matchRow.body,matchRow.literal⟩
  · simpa only [receipt,matchRow.origin] using src
  · simpa only [receipt,matchRow.origin] using matchRow.declared

theorem receipt_certification {rows : List Row} {b : SourceBundle} {i : Nat} {r : RegistryReceipt}
    (hr : (rows.zipIdx.map (receipt b))[i]? = some r) :
    r.certified = verifyPositive558 b r.declaration (canonicalWire i r.declaration) := by
  obtain ⟨a,_,rfl⟩ := registry_lookup hr
  rfl

theorem receipt_projection (rows : List Row) (b : SourceBundle) :
    (rows.zipIdx.map (receipt b)).map (·.declaration) = rows.map (·.declaration) := by
  simp only [List.map_map]
  change rows.zipIdx.map (fun a => a.1.declaration) = rows.map (·.declaration)
  suffices aux : ∀ (xs : List Row) (k : Nat),
      (xs.zipIdx k).map (fun a => a.1.declaration) = xs.map (·.declaration) by
    exact aux _ _
  intro xs
  induction xs with
  | nil => intro k; rfl
  | cons x xs next =>
    intro k
    simp [next]

def checked (s : Stage) (cur : Current) (same : cur.environment.source = s.bundle)
    (flags : ∀ i r, s.registry[i]? = some r →
      r.certified = verifyPositive558 s.bundle r.declaration (canonicalWire i r.declaration)) :
    CheckedTable cur := by
  refine ⟨certifiedRows s,?_⟩
  intro d h
  obtain ⟨r,member,rfl⟩ := List.mem_map.mp h
  have hf := List.mem_filter.mp member
  obtain ⟨i,loc⟩ := List.getElem?_of_mem hf.1
  have hm : verifyPositive558 cur.environment.source r.declaration (canonicalWire i r.declaration) = true := by
    rw [same,←flags i r loc]
    exact hf.2
  exact ((verify_positive_exact558 cur r.declaration _).mp hm).2.2

private theorem role_names_nodup {f : File} (sc : SyntaxScope f) : (RoleNames f).Nodup := by
  unfold SyntaxScope at sc
  simp only [Bool.and_eq_true_iff] at sc
  exact (of_decide_eq_true sc.1.1.1.2).2.1

theorem original_role_owner_unique {f : File} {i j : Nat} {n : String}
    (sc : SyntaxScope f) (hi : DeclRoleAt f i n) (hj : DeclRoleAt f j n) : i = j := by
  have nd := role_names_nodup sc
  unfold RoleNames List.Nodup at nd
  have pairs := List.pairwise_filterMap.mp nd
  have contra : ∀ {k l : Nat}, DeclRoleAt f k n → DeclRoleAt f l n → k < l → False := by
    intro k l hk hl ord
    obtain ⟨meth,b,r,sig,h⟩ := hk
    obtain ⟨meth',b',r',sig',h'⟩ := hl
    obtain ⟨s,hs,tag⟩ := Raw576.original_get_row h
    obtain ⟨t,ht,tag'⟩ := Raw576.original_get_row h'
    obtain ⟨kb,hks⟩ := List.getElem?_eq_some_iff.mp hs
    obtain ⟨lb,hlt⟩ := List.getElem?_eq_some_iff.mp ht
    have neq := pairs.rel_getElem_of_lt kb lb ord
    rw [hks,hlt] at neq
    exact neq n (by simp only [tag]) n (by simp only [tag']) rfl
  by_cases e : i = j
  · exact e
  · rcases Nat.lt_or_gt_of_ne e with x|x
    · exact False.elim (contra hi hj x)
    · exact False.elim (contra hj hi x)

theorem original_one_where_seed_per_registry_ordinal {f : File} {a b : WhereSeed}
    (sc : SyntaxScope f) (ha : OriginalWhereSeed f a) (hb : OriginalWhereSeed f b)
    (idx : a.registryOrdinal = b.registryOrdinal) : a = b := by
  obtain ⟨d,c,loc,cl,sp,role,_,binder⟩ := ha
  obtain ⟨e,w,loc',cl',sp',role',_,binder'⟩ := hb
  rw [←idx] at loc'
  obtain ⟨de,src⟩ := Prod.mk.inj (Option.some.inj (loc.symm.trans loc'))
  subst e
  have cw : c = w := Option.some.inj (cl.symm.trans cl')
  subst w
  have sameRole := original_role_owner_unique sc role role'
  have sameSpan := sp.trans sp'.symm
  have sameBinder : a.binderKey = b.binderKey :=
    binder.trans ((congrArg key src).trans binder'.symm)
  cases a
  cases b
  congr

theorem where_sound {f : File} {rows : List Row}
    (sc : SyntaxScope f) (h : Registry578.rowsOf f = some rows)
    {w : WhereSeed} (m : w ∈ rows.zipIdx.filterMap whereRow) : OriginalWhereSeed f w := by
  obtain ⟨⟨a,i⟩,member,hit⟩ := List.mem_filterMap.mp m
  obtain ⟨d,j,loc,ha⟩ := (Registry578.ordered_rows_exact h).2 i a (List.mem_zipIdx_iff_getElem?.mp member)
  have child := ha.child_exact
  cases p : d.prereq with
  | none =>
    rw [p] at child
    simp [whereRow,child] at hit
  | some cl =>
    rw [p] at child
    obtain ⟨k,owner,child⟩ := child
    have shape := (Registry578.literal_child_total sc loc p).1
    simp only [whereRow,child,Option.map_some,Option.some.injEq] at hit
    subst w
    simpa only [ha.origin] using
      (show OriginalWhereSeed f ⟨i,j,cl.span,k,key j⟩ from
        ⟨d,cl,loc,p,rfl,Registry578.child_owner_sound owner,shape,rfl⟩)

theorem where_complete {f : File} {rows : List Row}
    (sc : SyntaxScope f) (h : Registry578.rowsOf f = some rows)
    {w : WhereSeed} (hw : OriginalWhereSeed f w) : w ∈ rows.zipIdx.filterMap whereRow := by
  have known := hw
  obtain ⟨d,cl,orig,pre,_,_,_,_⟩ := hw
  have allRows := Registry578.ordered_rows_exact h
  have inbounds : w.registryOrdinal < rows.length := by
    rw [allRows.1]
    exact (List.getElem?_eq_some_iff.mp orig).choose
  let a := rows[w.registryOrdinal]
  have ha : rows[w.registryOrdinal]? = some a := List.getElem?_eq_getElem inbounds
  obtain ⟨e,j,k,m⟩ := allRows.2 w.registryOrdinal a ha
  have ⟨eq,same⟩ := Prod.mk.inj (Option.some.inj (k.symm.trans orig))
  subst e j
  have child := m.child_exact
  rw [pre] at child
  obtain ⟨r,_,child⟩ := child
  let w' : WhereSeed := ⟨w.registryOrdinal,a.source,cl.span,r,key a.source⟩
  have mw : w' ∈ rows.zipIdx.filterMap whereRow :=
    List.mem_filterMap.mpr ⟨(a,w.registryOrdinal),List.mem_zipIdx_iff_getElem?.mpr ha,by simp [whereRow,child,w']⟩
  have eq := original_one_where_seed_per_registry_ordinal sc (where_sound sc h mw) known rfl
  rwa [eq] at mw

theorem where_nodup (rows : List Row) : (rows.zipIdx.filterMap whereRow).Nodup := by
  apply (Emit574.zip_original_ordinal_order rows).filterMap whereRow
  rintro ⟨a,i⟩ ⟨b,j⟩ hij x hx y hy eq
  cases ca : a.child with
  | none => simp [whereRow,ca] at hx
  | some pair =>
    rcases pair with ⟨sp,k⟩
    cases cb : b.child with
    | none => simp [whereRow,cb] at hy
    | some pair' =>
      rcases pair' with ⟨sp',k'⟩
      simp only [whereRow,ca,cb,Option.map_some,Option.some.injEq] at hx hy
      rw [←hx,←hy] at eq
      have same : i = j := congrArg WhereSeed.registryOrdinal eq
      omega

theorem exact_stage {f : File} {q : Nat} {c : Call} {p : TypedPrefix} {rows : List Row}
    (sc : SyntaxScope f) (hr : Registry578.rowsOf f = some rows)
    (eqs : p.equations = Raw576.equations f q c) :
    ExactStage f q c p (stage f q c p rows) := by
  refine ⟨written_bundle_metadata f rows,?_,?_,?_,?_,?_,?_,where_nodup rows,?_,?_,rfl⟩
  · simpa only [stage,List.length_map,List.length_zipIdx] using (Registry578.ordered_rows_exact hr).1
  · intro i a ha
    exact registry_reads_written_rows hr ha
  · exact (receipt_projection rows _).symm
  · intro i a ha
    exact receipt_certification ha
  · intro cur same _
    exact ⟨checked _ cur same (fun _ _ loc => receipt_certification loc),rfl⟩
  · intro a
    exact ⟨where_sound sc hr,where_complete sc hr⟩
  · rw [eqs]
    exact Raw578.index_order f q c
  · intro a ha
    exact Raw578.seeds_original eqs ha

end Yulang.GeneralDeclarativeI65.I72.SurfaceA1Goal570.S1.S2.S3.Shell578
