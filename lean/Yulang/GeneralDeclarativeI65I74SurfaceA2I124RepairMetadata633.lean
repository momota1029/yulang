import Yulang.GeneralDeclarativeI65I74SurfaceA2I124StageTwoRepair
import Yulang.GeneralDeclarativeI65I74SurfaceA2I124Lexical631

namespace Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi

set_option linter.unusedSimpArgs false
set_option maxHeartbeats 900000

private theorem member_present633 (r : Role629) (n : String) :
    (getMember r n).isSome = true ↔ ∃ k df, MemberWritten r n k df := by
  constructor
  · intro h
    obtain ⟨⟨k,df⟩,e⟩ := Option.isSome_iff_exists.mp h
    exact ⟨k,df,(member_lookup_iff r n k df).mp e⟩
  · rintro ⟨k,df,h⟩
    rw [(member_lookup_iff r n k df).mpr h]
    rfl

private theorem enum_present633 (f : Source) (n : String) :
    (getEnum f n).isSome = true ↔ ∃ i t, EnumWritten f n t i := by
  constructor
  · intro h
    obtain ⟨⟨i,t⟩,e⟩ := Option.isSome_iff_exists.mp h
    exact ⟨i,t,(enum_lookup_iff f n t i).mp e⟩
  · rintro ⟨i,t,h⟩
    rw [(enum_lookup_iff f n t i).mpr h]
    rfl

/-- Match the three allowed output shapes to the independently written
clauses. A nominal output must resolve to a unique written member and enum;
the projection branch deliberately does not decide the where holder here. -/
theorem consumer_output_shape_exact633 (f : Source2) (d : Impl2) (r : Role2) :
    validConsumerOutputs f d r = true ↔
      ((d.outputs = [] ∧ r.declaration.types = []) ∨
       (∃ n a i t k df,d.outputs = [(n,.ordinary (.named a))] ∧
          r.declaration.types.length = 1 ∧ MemberWritten r.declaration n k df ∧
          EnumWritten f.shadow a t i) ∨
       (∃ n b m,d.outputs = [(n,.project b m)] ∧ r.declaration.types = [(n,none)] ∧
          d.wheres.length = 1)) := by
  constructor
  · intro h
    cases e : d.outputs with
    | nil =>
      exact Or.inl ⟨rfl, List.isEmpty_iff.mp (by simpa only [validConsumerOutputs,e] using h)⟩
    | cons x xs =>
      cases xs with
      | cons y ys => simp [validConsumerOutputs,e] at h
      | nil =>
        obtain ⟨n,a⟩ := x
        cases a with
        | ordinary a =>
          cases a with
          | named v =>
            rw [validConsumerOutputs,e] at h
            simp only [Bool.and_eq_true,beq_iff_eq,member_present633,enum_present633] at h
            obtain ⟨⟨hl,⟨k,df,hm⟩⟩,i,t,he⟩ := h
            exact Or.inr (Or.inl ⟨n,v,i,t,k,df,rfl,hl,hm,he⟩)
          | outVar _ => simp [validConsumerOutputs,e] at h
        | project b m =>
          rw [validConsumerOutputs,e] at h
          simp only [Bool.and_eq_true,beq_iff_eq] at h
          exact Or.inr (Or.inr ⟨n,b,m,rfl,h.1,h.2⟩)
  · rintro (⟨e,t⟩ | ⟨n,a,i,t,k,df,e,l,hm,he⟩ | ⟨n,b,m,e,t,l⟩)
    · simp [validConsumerOutputs,e,t]
    · simp [validConsumerOutputs,e,l,(member_lookup_iff _ _ _ _).mpr hm,
        (enum_lookup_iff _ _ _ _).mpr he]
    · simp [validConsumerOutputs,e,t,l]

private theorem lexical_body_ignores_scopes633 (role : Role629) (d : Impl2) :
    RawBody role ⟨d.role,.listVar "shadow",d.wheres.map aWhereShadow,d.outputs,d.body⟩ ↔
    RawBody role ⟨d.role,.listVar "shadow",[],d.outputs,d.body⟩ := Iff.rfl

private theorem body_read_exists633 (f : Source2) (i ri : Nat) (d : Impl2) (r : Role2) :
    (∃ o,getBody f.shadow i ri r.declaration
      ⟨d.role,.listVar "shadow",d.wheres.map aWhereShadow,d.outputs,d.body⟩ = some o) ↔
    RawBody r.declaration ⟨d.role,.listVar "shadow",[],d.outputs,d.body⟩ := by
  refine Iff.trans ?_ (lexical_body_ignores_scopes633 _ _)
  rw [body_from_bytes_iff f.shadow i ri]
  exact exists_congr fun _ => effective_body_iff _ _ _ _ _ _

/-- Under the original row occurrences, repaired metadata succeeds exactly
for the written body/output classification, distinct ordinary binders,
and every independent where clause. No metadata receipt is a premise. -/
theorem repaired_metadata_present_exact633 {f : Source2} {s : Seat2} {d : Impl2} {r : Role2}
    (row : f.rows[s.owner]? = some (.impl d)) (role : RoleRowWritten f s.roleRow r) :
    (∃ o,meta2WithUniqueMembersI124 f s = some o) ↔
      MultiBodyWritten f d r ∧ (d.heads.flatMap Pat.vars).Nodup ∧
        ∀ w ∈ d.wheres, RawWhereWritten f d w := by
  have ra := (role_position_iff f s.roleRow r).mpr role
  have guards : (!(d.wheres.all (validateWhereUnique632 f d)) ||
      !(decide (d.heads.flatMap Pat.vars).Nodup) || !validConsumerOutputs f d r) = false ↔
        (∀ w ∈ d.wheres, RawWhereWritten f d w) ∧ (d.heads.flatMap Pat.vars).Nodup ∧
          validConsumerOutputs f d r = true := by
    simp [Bool.or_eq_false_iff,List.all_eq_true,validate_where_unique_exact632,and_assoc]
  unfold MultiBodyWritten
  rw [← consumer_output_shape_exact633 f d r,← body_read_exists633 f s.owner s.roleRow d r]
  simp only [meta2WithUniqueMembersI124,row,ra,Option.bind_eq_bind,Option.bind_some,
    Option.bind_eq_some_iff]
  constructor
  · rintro ⟨o,b,rb,ok⟩
    split at ok
    · contradiction
    · rename_i okGuard
      have hw := guards.mp (by simpa using okGuard)
      exact ⟨⟨⟨b,rb⟩,hw.2.2⟩,hw.2.1,hw.1⟩
  · rintro ⟨⟨⟨b,rb⟩,v⟩,n,w⟩
    have hg := guards.mpr ⟨w,n,v⟩
    refine ⟨{b with origin := {b.origin with site := asOldBodySite f s.owner r d b.text b.origin.isDefault s.roleRow}},b,rb,?_⟩
    simp [hg]

end Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi
