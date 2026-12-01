import Yulang.GeneralDeclarativeI65I74G21WholeDiscovery536

set_option backward.isDefEq.respectTransparency false
namespace Yulang.G21OriginalKind535

open GeneralDeclarativeI65 (visible)

def DiscoveredProjection536.cell (d : DiscoveredProjection536) : InputKindCell :=
  ⟨d.wire.argumentOrdinal,d.wire.lowerOrigin,d.wire.upperOrigin,d.kinds⟩

private theorem mapM_read536 {A B : Type} {f : A → Option B} {as : List A} {bs : List B}
    (ok : as.mapM f = some bs) :
    bs.length = as.length ∧ ∀ (i : Nat) b, bs[i]? = some b → ∃ a, as[i]? = some a ∧ f a = some b := by
  induction as generalizing bs with
  | nil =>
    cases Option.some.inj ok
    simp
  | cons a rest ih =>
    rw [List.mapM_cons] at ok
    obtain ⟨b,atHead,right⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨tail,atTail,result⟩ := Option.bind_eq_some_iff.mp right
    cases Option.some.inj result
    have induct := ih atTail
    refine ⟨congrArg Nat.succ induct.1,?_⟩
    intro i value hv
    cases i with
    | zero =>
      cases Option.some.inj hv
      exact ⟨a,rfl,atHead⟩
    | succ j => exact induct.2 j value hv

theorem discover_input_reads_exact_source536 {s q i a d} (found : discoverInput536 s q i a = some d) :
    d.wire.candidateOrdinal = i ∧ d.wire.argumentOrdinal = a ∧
      projectOriginalMixedHead s q d.wire d.kinds = some d.code := by
  have mem : d ∈ discoverAuthoredProjections536 s q i a := by
    unfold discoverInput536 at found
    revert found
    generalize eq : discoverAuthoredProjections536 s q i a = xs
    cases xs with
    | nil => simp
    | cons x xs =>
      intro h
      cases Option.some.inj h
      exact List.mem_cons_self ..
  obtain ⟨cand,arg,h⟩ := discovery_is_exact_for_all_authored_origin_pairs536.mp mem
  exact ⟨cand,arg,the_checked_projection_is_sound_and_complete_on_the_independent_flat_rule.mpr h⟩

theorem complete_discovery_retains_every_candidate_input_index536
    {s q i rows} (made : discoverEveryInput536 s q i = some rows) :
    rows.length = q.demand.arguments.length ∧
    ∀ a d, rows[a]? = some d → discoverInput536 s q i a = some d := by
  obtain ⟨_,_,body⟩ := Option.bind_eq_some_iff.mp made
  split at body
  · have ⟨len,atIndex⟩ := mapM_read536 body
    refine ⟨len.trans (List.length_range ..),?_⟩
    intro a d found
    obtain ⟨b,range,read⟩ := atIndex a d found
    have inside := (List.getElem?_eq_some_iff.mp range).1
    have exact : a = b := Option.some.inj ((List.getElem?_range (by simpa using inside)).symm.trans range)
    simpa only [←exact] using read
  · cases body

private theorem mapM_by_each536 {A B : Type} {f : A → Option B} {g : A → B} {xs : List A}
    (h : ∀ x ∈ xs, f x = some (g x)) :
    xs.mapM f = some (xs.map g) := by
  induction xs with
  | nil => rfl
  | cons x rest ih =>
    simp [List.mapM_cons,h _ (List.mem_cons_self ..),ih (fun y hy => h y (List.mem_cons_of_mem x hy))]

theorem generated_original_tape_replays_without_a_supplied_origin_cert536 {s q i rows}
    (made : discoverEveryInput536 s q i = some rows) :
    projectAllAuthoredInputs536 s q i (rows.map DiscoveredProjection536.cell) =
      some (rows.map DiscoveredProjection536.code) := by
  have ⟨len,atIndex⟩ := complete_discovery_retains_every_candidate_input_index536 made
  have cover := every_argument_discovery_exists_iff_the_original_scoped_source_is_complete536.mp ⟨rows,made⟩
  obtain ⟨⟨d,vis,lenD⟩,_⟩ := cover
  have sameWire {a : DiscoveredProjection536} (h : a ∈ rows) :
      a.cell.wire i = a.wire ∧ projectOriginalMixedHead s q a.wire a.kinds = some a.code := by
    obtain ⟨k,hk⟩ := List.getElem?_of_mem h
    have read := discover_input_reads_exact_source536 (atIndex k a hk)
    refine ⟨?_,read.2.2⟩
    cases a with
    | mk w kinds code =>
      cases w with
      | mk candidate arg low high =>
        have eq : candidate = i := read.1
        subst candidate
        rfl
  have order : (rows.map DiscoveredProjection536.cell).map InputKindCell.ordinal =
      List.range q.demand.arguments.length := by
    apply List.ext_getElem?
    intro a
    by_cases bound : a < rows.length
    · let row := rows[a]
      have exact : rows[a]? = some row := List.getElem?_eq_getElem bound
      have sourced := discover_input_reads_exact_source536 (atIndex a row exact)
      rw [List.getElem?_map,List.getElem?_map,exact,List.getElem?_range (len ▸ bound)]
      exact congrArg some sourced.2.1
    · rw [List.getElem?_map,List.getElem?_map,List.getElem?_eq_none (Nat.le_of_not_gt bound)]
      symm
      exact List.getElem?_eq_none (by simpa [len] using Nat.le_of_not_gt bound)
  have accepted : checkCandidateKindTape s q i (rows.map DiscoveredProjection536.cell) = true := by
    apply candidate_tape_retains_all_actual_argument_ordinals.mpr
    refine ⟨d,vis,lenD,order,?_⟩
    intro cell hc
    obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hc
    have w := sameWire hr
    rw [w.1]
    exact positive_raw_projection_requires_full_original_kind_tape w.2
  have every : (rows.map DiscoveredProjection536.cell).mapM
      (fun c => projectOriginalMixedHead s q (c.wire i) c.kinds) =
      some (rows.map DiscoveredProjection536.code) := by
    rw [List.mapM_map]
    exact mapM_by_each536 (fun r hr => by
      change projectOriginalMixedHead s q (r.cell.wire i) r.kinds = some r.code
      rw [(sameWire hr).1]
      exact (sameWire hr).2)
  simp [projectAllAuthoredInputs536,accepted,every]

end Yulang.G21OriginalKind535
