import Yulang.I140NamedScopeResolve674

/-! Proof-only bridge: executable scans characterize the authored occurrence,
lexical path, collision, and priority judgments. -/
namespace Dots.I140.C674

theorem direct_mem (caller path : Path) (t : Tree) (n : String) (l : Located) (v : Access) :
    ⟨l,v⟩ ∈ directs caller path t n ↔
      l.origin = path ∧ t.entries[l.ordinal]? = some (.binding v l.decl) ∧
        l.decl.name = n ∧ Sees caller path v := by
  rw [directs, List.mem_filterMap]
  constructor
  · rintro ⟨⟨entry,i⟩,hi,h⟩
    cases entry with
    | useOne => contradiction
    | binding access d =>
      dsimp at h
      split at h
      · rename_i yes
        have he := Option.some.inj h
        cases he
        exact ⟨rfl,List.mk_mem_zipIdx_iff_getElem?.mp hi,yes⟩
      · contradiction
  · obtain ⟨p,i,d⟩ := l
    rintro ⟨rfl,h,y,z⟩
    refine ⟨(.binding v d,i),List.mk_mem_zipIdx_iff_getElem?.mpr h,?_⟩
    simp [y,z]

theorem alias_mem (caller path : Path) (t : Tree) (n : String) (i : Nat) (q : Ref) :
    (i,q) ∈ aliases caller path t n ↔ ImportAt caller path t n i q := by
  rw [aliases, List.mem_filterMap, ImportAt]
  constructor
  · rintro ⟨⟨entry,j⟩,hj,h⟩
    cases entry with
    | binding => contradiction
    | useOne v alias target =>
      dsimp at h
      split at h
      · rename_i yes
        obtain rfl := yes.1
        have he := Option.some.inj h
        cases he
        exact ⟨v,List.mk_mem_zipIdx_iff_getElem?.mp hj,yes.2⟩
      · contradiction
  · rintro ⟨v,h,y⟩
    refine ⟨(.useOne v n q,i),List.mk_mem_zipIdx_iff_getElem?.mpr h,?_⟩
    simp [y]

theorem binding_iff_mem (caller path : Path) (t : Tree) (n : String) (l : Located) :
    BindingAt caller path t n l ↔ ∃ v, ⟨l,v⟩ ∈ directs caller path t n := by
  simp only [BindingAt,direct_mem]

theorem at_same_ordinal {caller path : Path} {t : Tree} {n : String} {l k : Located}
    (a : BindingAt caller path t n l) (b : BindingAt caller path t n k)
    (h : l.ordinal = k.ordinal) : l = k := by
  obtain ⟨v,hl,el,_,_⟩ := a
  obtain ⟨u,hk,ek,_,_⟩ := b
  rw [h,ek] at el
  have he : l.decl = k.decl := (Entry.binding.inj (Option.some.inj el)).2.symm
  cases l
  cases k
  simp_all

theorem selected_direct_unique {caller path : Path} {t : Tree} {n : String} {l k : Located}
    (a : SelectedDirect caller path t n l) (b : SelectedDirect caller path t n k) : l = k := by
  rcases a.2 with hu | ha
  · exact (hu k b.1).symm
  rcases b.2 with hu | hb
  · exact hu l a.1
  exact at_same_ordinal a.1 b.1 (Nat.le_antisymm (hb l a.1).2 (ha k b.1).2)

theorem plain_direct_iff {caller path : Path} {t : Tree} {n : String} {h : DirectHit}
    (hmem : h ∈ directs caller path t n) :
    PlainMyAt t h.located ↔ h.access = .localOnly ∧ h.located.decl.isReceiver := by
  obtain ⟨l,v⟩ := h
  obtain ⟨_,h,_,_⟩ := (direct_mem _ _ _ _ _ _).mp hmem
  simp [PlainMyAt,h]

theorem eligible_exact {caller path : Path} {t : Tree} {n : String} {h : DirectHit}
    (hm : h ∈ directs caller path t n) :
    eligible (directs caller path t n) h = true ↔
      SelectedDirect caller path t n h.located := by
  have hb : BindingAt caller path t n h.located :=
    (binding_iff_mem _ _ _ _ _).mpr ⟨h.access,hm⟩
  change _ ↔ _ ∧ _
  simp only [eligible,Bool.or_eq_true,List.all_eq_true,decide_eq_true_eq]
  constructor
  · intro p
    refine ⟨hb,?_⟩
    rcases p with u | m
    · left
      intro l hl
      obtain ⟨v,hv⟩ := (binding_iff_mem _ _ _ _ _).mp hl
      exact u ⟨l,v⟩ hv
    · right
      intro l hl
      obtain ⟨v,hv⟩ := (binding_iff_mem _ _ _ _ _).mp hl
      have p := m ⟨l,v⟩ hv
      exact ⟨(plain_direct_iff hv).mpr ⟨p.1,p.2.1⟩,p.2.2⟩
  · rintro ⟨_,u | m⟩
    · left
      intro d hd
      exact u d.located ((binding_iff_mem _ _ _ _ _).mpr ⟨d.access,hd⟩)
    · right
      intro d hd
      have p := m d.located ((binding_iff_mem _ _ _ _ _).mpr ⟨d.access,hd⟩)
      exact ⟨((plain_direct_iff hd).mp p.1).1,((plain_direct_iff hd).mp p.1).2,p.2⟩

theorem chooseDirect_exact (caller path : Path) (t : Tree) (n : String) (l : Located) :
    chooseDirect (directs caller path t n) = some l ↔ SelectedDirect caller path t n l := by
  let ds := directs caller path t n
  constructor
  · intro h
    obtain ⟨hit,hh,e⟩ := Option.map_eq_some_iff.mp h
    subst l
    exact (eligible_exact (List.mem_of_find?_eq_some hh)).mp (List.find?_some hh)
  · intro h
    obtain ⟨v,hv⟩ := (binding_iff_mem _ _ _ _ _).mp h.1
    have hp := (eligible_exact hv).mpr h
    cases found : ds.find? (eligible ds) with
    | none =>
      exact False.elim ((List.find?_eq_none.mp found) ⟨l,v⟩ hv hp)
    | some hit =>
      have he := (eligible_exact (List.mem_of_find?_eq_some found)).mp (List.find?_some found)
      change ((ds.find? (eligible ds)).map DirectHit.located) = some l
      rw [found]
      exact congrArg some (selected_direct_unique he h)

private theorem chooseAlias_exact (xs : List (Nat × Ref)) (h : Nat × Ref) :
    chooseAlias xs = some h ↔ h ∈ xs ∧ ∀ j ∈ xs, j = h := by
  constructor
  · intro z
    have hq : xs.all (fun j => decide (j = h)) = true :=
      List.find?_some (p := fun i : Nat × Ref => xs.all (fun j => decide (j = i))) z
    exact ⟨List.mem_of_find?_eq_some z,fun j hj => of_decide_eq_true ((List.all_eq_true.mp hq) j hj)⟩
  · rintro ⟨hm,hu⟩
    unfold chooseAlias
    cases e : xs.find? (fun i => xs.all (fun j => decide (j = i))) with
    | none =>
      have yes : xs.all (fun j => decide (j = h)) = true :=
        List.all_eq_true.mpr (fun j hj => decide_eq_true_eq.mpr (hu j hj))
      exact False.elim ((List.find?_eq_none.mp e) h hm yes)
    | some got =>
      rw [hu got (List.mem_of_find?_eq_some e)]

private theorem no_direct_iff (caller path : Path) (t : Tree) (n : String) :
    directs caller path t n = [] ↔ ¬ ∃ l, BindingAt caller path t n l := by
  rw [List.eq_nil_iff_forall_not_mem]
  constructor
  · rintro h ⟨l,hl⟩
    obtain ⟨v,hv⟩ := (binding_iff_mem _ _ _ _ _).mp hl
    exact h _ hv
  · rintro h ⟨l,v⟩ hv
    exact h ⟨l,(binding_iff_mem _ _ _ _ _).mpr ⟨v,hv⟩⟩

private theorem no_alias_iff (caller path : Path) (t : Tree) (n : String) :
    aliases caller path t n = [] ↔ ¬ ∃ i q, ImportAt caller path t n i q := by
  rw [List.eq_nil_iff_forall_not_mem]
  constructor
  · rintro h ⟨i,q,hq⟩
    exact h _ ((alias_mem _ _ _ _ _ _).mpr hq)
  · rintro h ⟨i,q⟩ hq
    exact h ⟨i,q,(alias_mem _ _ _ _ _ _).mp hq⟩

private theorem alias_bridge (caller path : Path) (t : Tree) (n : String) (i : Nat) (q : Ref) :
    chooseAlias (aliases caller path t n) = some (i,q) ↔
      ImportAt caller path t n i q ∧
        (∀ j v, ImportAt caller path t n j v → j = i ∧ v = q) := by
  rw [chooseAlias_exact, alias_mem]
  constructor
  · rintro ⟨h,q'⟩
    exact ⟨h,fun j v hv => Prod.mk.inj (q' (j,v) ((alias_mem _ _ _ _ _ _).mpr hv))⟩
  · rintro ⟨h,q'⟩
    refine ⟨h,?_⟩
    rintro ⟨j,v⟩ hv
    obtain ⟨rfl,rfl⟩ := q' j v ((alias_mem _ _ _ _ _ _).mp hv)
    rfl

theorem atName_occupied {tree t : Tree} {caller path : Path} {n : String} {l : Located}
    (h : AtName tree caller path t n l) : Occupied caller path t n :=
  h.elim (fun a => .inl ⟨l,a.1.1⟩) (fun a =>
    let ⟨i,q,hi,_⟩ := a.2
    .inr ⟨i,q,hi⟩)

theorem occupied_exact (caller path : Path) (t : Tree) (n : String) :
    ((directs caller path t n).isEmpty && (aliases caller path t n).isEmpty) = true ↔
      ¬ Occupied caller path t n := by
  simp only [Bool.and_eq_true,List.isEmpty_iff,no_direct_iff,no_alias_iff,Occupied,not_or]

theorem chooseAt_exact (tree t : Tree) (caller path : Path) (n : String) (l : Located) :
    chooseAt tree path (directs caller path t n) (aliases caller path t n) = some l ↔
      AtName tree caller path t n l := by
  cases hi : aliases caller path t n with
  | nil =>
    have nz := (no_alias_iff _ _ _ _).mp hi
    rw [chooseAt, chooseDirect_exact]
    unfold AtName
    constructor
    · exact fun h => .inl ⟨h,nz⟩
    · rintro (h | h)
      · exact h.1
      · exact False.elim (nz (by
          obtain ⟨i,q,hi,_⟩ := h.2
          exact ⟨i,q,hi⟩))
  | cons i is =>
    have nonempty : ∃ i q, ImportAt caller path t n i q := by
      obtain ⟨k,q⟩ := i
      exact ⟨k,q,(alias_mem _ _ _ _ _ _).mp (by rw [hi]; simp)⟩
    cases hd : directs caller path t n with
    | nil =>
      have nz := (no_direct_iff _ _ _ _).mp hd
      change (chooseAlias (i :: is)).bind
        (fun z => (follow path [] tree z.2.qualifier).bind fun target =>
          chooseDirect (directs path z.2.qualifier target z.2.name)) = some l ↔ _
      rw [← hi]
      simp only [Option.bind_eq_some_iff,follow_exact,chooseDirect_exact]
      constructor
      · rintro ⟨⟨j,q⟩, hitAlias,target,tr,sel⟩
        obtain ⟨hm,hu⟩ := (alias_bridge _ _ _ _ _ _).mp hitAlias
        exact .inr ⟨nz,j,q,hm,hu,target,tr,sel⟩
      · rintro (h | ⟨_,j,q,hm,hu,target,tr,sel⟩)
        · exact False.elim (h.2 nonempty)
        · exact ⟨(j,q),(alias_bridge _ _ _ _ _ _).mpr ⟨hm,hu⟩,target,tr,sel⟩
    | cons d ds =>
      have ex : ∃ l, BindingAt caller path t n l := by
        refine ⟨d.located,(binding_iff_mem _ _ _ _ _).mpr ⟨d.access,?_⟩⟩
        have he : ⟨d.located,d.access⟩ = d := by cases d; rfl
        rw [he,hd]
        simp
      constructor
      · intro h
        contradiction
      · rintro (h | h)
        · exact False.elim (h.2 nonempty)
        · exact False.elim (h.1 ex)


private def HoldsAt (tree : Tree) (caller : Path) (q : Ref) (s : Path) (l : Located) : Prop :=
  ∃ t, Reach caller [] tree (s ++ q.qualifier) t ∧ AtName tree caller (s ++ q.qualifier) t q.name l

private def HasAt (tree : Tree) (caller : Path) (q : Ref) (s : Path) : Prop :=
  ∃ t, Reach caller [] tree (s ++ q.qualifier) t ∧ Occupied caller (s ++ q.qualifier) t q.name

private theorem holds_has {tree : Tree} {caller s : Path} {q : Ref} {l : Located}
    (h : HoldsAt tree caller q s l) : HasAt tree caller q s := by
  obtain ⟨t,tr,ht⟩ := h
  exact ⟨t,tr,atName_occupied ht⟩

private theorem first_scope (tree : Tree) (caller : Path) (q : Ref) (s : Path)
    (ss : List Path) (l : Located) :
    search tree caller q (s :: ss) = some l ↔
      HoldsAt tree caller q s l ∨ (¬ HasAt tree caller q s ∧ search tree caller q ss = some l) := by
  let p := s ++ q.qualifier
  cases h : follow caller [] tree p with
  | none =>
    have hn : ¬ HasAt tree caller q s := by
      rintro ⟨t,tr,_⟩
      have ht := (follow_exact _ _ _ _ _).mpr tr
      change follow caller [] tree p = some t at ht
      rw [h] at ht
      contradiction
    have hh : ¬ HoldsAt tree caller q s l := fun k => hn (holds_has k)
    change (match follow caller [] tree p with
      | none => search tree caller q ss
      | some t => if (directs caller p t q.name).isEmpty && (aliases caller p t q.name).isEmpty
        then search tree caller q ss
        else chooseAt tree p (directs caller p t q.name) (aliases caller p t q.name)) = _ ↔ _
    simp [h,hh,hn]
  | some t =>
    have tr := (follow_exact caller [] tree p t).mp h
    have det (t' : Tree) (k : Reach caller [] tree p t') : t' = t :=
      Option.some.inj (((follow_exact _ _ _ _ _).mpr k).symm.trans h)
    have ho : HasAt tree caller q s ↔ Occupied caller p t q.name := by
      constructor
      · rintro ⟨t',ht,occ⟩
        obtain rfl := det t' ht
        exact occ
      · exact fun o => ⟨t,tr,o⟩
    have hh : HoldsAt tree caller q s l ↔ AtName tree caller p t q.name l := by
      constructor
      · rintro ⟨t',ht,occ⟩
        obtain rfl := det t' ht
        exact occ
      · exact fun o => ⟨t,tr,o⟩
    change (match follow caller [] tree p with
      | none => search tree caller q ss
      | some tp => if (directs caller p tp q.name).isEmpty && (aliases caller p tp q.name).isEmpty
        then search tree caller q ss
        else chooseAt tree p (directs caller p tp q.name) (aliases caller p tp q.name)) = _ ↔ _
    rw [h]
    change (if (directs caller p t q.name).isEmpty && (aliases caller p t q.name).isEmpty
      then search tree caller q ss
      else chooseAt tree p (directs caller p t q.name) (aliases caller p t q.name)) = _ ↔ _
    by_cases empty : ((directs caller p t q.name).isEmpty &&
        (aliases caller p t q.name).isEmpty) = true
    · have hn := (occupied_exact _ _ _ _).mp empty
      have no : ¬ AtName tree caller p t q.name l := fun k => hn (atName_occupied k)
      simp [empty,ho,hh,hn,no]
    · have hp : Occupied caller p t q.name :=
        Classical.byContradiction (fun no => empty ((occupied_exact _ _ _ _).mpr no))
      simp [empty,ho,hh,hp,chooseAt_exact]

private theorem search_exact (tree : Tree) (caller : Path) (q : Ref)
    (ss : List Path) (l : Located) (sorted : ss.Pairwise (fun a b => b.length < a.length)) :
    search tree caller q ss = some l ↔
      ∃ s ∈ ss, HoldsAt tree caller q s l ∧
        ∀ v ∈ ss, s.length < v.length → ¬ HasAt tree caller q v := by
  induction ss with
  | nil => simp [search]
  | cons s ss ih =>
    obtain ⟨longer,ordered⟩ := List.pairwise_cons.mp sorted
    rw [first_scope,ih ordered]
    constructor
    · rintro (ht | ⟨hn, v,hv,yes,rest⟩)
      · refine ⟨s,by simp,ht,?_⟩
        intro t h th
        rw [List.mem_cons] at h
        rcases h with rfl | h
        · exact False.elim (Nat.lt_irrefl _ th)
        · exact False.elim (Nat.lt_asymm th (longer t h))
      · refine ⟨v,List.mem_cons_of_mem _ hv,yes,?_⟩
        intro u ha hu
        rw [List.mem_cons] at ha
        rcases ha with rfl | ha
        · exact hn
        · exact rest u ha hu
    · rintro ⟨v, hv,yes,rest⟩
      rw [List.mem_cons] at hv
      rcases hv with rfl | hv
      · exact .inl yes
      · refine .inr ⟨rest s (by simp) (longer v hv), v,hv,yes,?_⟩
        exact fun t ht => rest t (List.mem_cons_of_mem _ ht)

private theorem scopes_mem (caller s : Path) :
    s ∈ (((List.range (caller.length+1)).reverse).map (fun i => caller.take i)) ↔ Prefix s caller := by
  simp only [List.mem_map,List.mem_reverse,List.mem_range]
  constructor
  · rintro ⟨i,hi,rfl⟩
    have le : i ≤ caller.length := by omega
    simp [Prefix,List.length_take,Nat.min_eq_left le]
  · intro h
    change caller.take s.length = s at h
    have hs := congrArg List.length h
    rw [List.length_take] at hs
    exact ⟨s.length,by omega,h⟩

private theorem scopes_sorted (caller : Path) :
    ((((List.range (caller.length+1)).reverse).map (fun i => caller.take i))).Pairwise
      (fun a b => b.length < a.length) := by
  rw [List.pairwise_map]
  have d : ((List.range (caller.length+1)).reverse).Pairwise (fun a b => b < a) :=
    List.pairwise_reverse.mpr List.pairwise_lt_range
  apply d.imp_of_mem
  intro a b ha hb hab
  have al : a ≤ caller.length := by
    have := List.mem_range.mp (List.mem_reverse.mp ha)
    omega
  have bl : b ≤ caller.length := by omega
  simpa only [List.length_take,Nat.min_eq_left al,Nat.min_eq_left bl] using hab

/-- The primary correspondence: it quantifies over failed lookups and all
wordings/ASTs in the represented fragment, not just successful fixtures. -/
theorem resolve_exact (tree : Tree) (caller : Path) (q : Ref) (l : Located) :
    resolve tree caller q = some l ↔ Resolves tree caller q l := by
  change ((follow caller [] tree caller).bind
    (fun _ => search tree caller q
      (((List.range (caller.length+1)).reverse).map (fun i => caller.take i)))) = some l ↔ _
  simp only [Option.bind_eq_some_iff, follow_exact, search_exact _ _ _ _ _ (scopes_sorted caller),
    scopes_mem, Resolves]
  constructor
  · rintro ⟨own,hOwn,s,hS,⟨t,tr,ht⟩,near⟩
    exact ⟨⟨own,hOwn⟩,s,t,hS,tr,ht,fun v u hv hle hu hOcc =>
      near v hv hle ⟨u,hu,hOcc⟩⟩
  · rintro ⟨⟨own,hOwn⟩,s,t,hS,tr,ht,near⟩
    exact ⟨own,hOwn,s,hS,⟨t,tr,ht⟩,fun v hv hle ⟨u,hu,ho⟩ =>
      near v u hv hle hu ho⟩

end Dots.I140.C674
