import Yulang.GeneralDeclarativeI65I74SurfaceA2I124MultiHeads631

namespace Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi

set_option linter.unusedSimpArgs false

/-- Total count on any name omitted from the filtered input's support is
zero. Checking every written input name is thus enough. -/
private theorem count_zero_when_absent (xs : List String) {v : String} (h : v ∉ xs) :
    (xs.filter (· == v)).length = 0 := by
  rw [List.length_eq_zero_iff]
  apply List.filter_eq_nil_iff.mpr
  intro x hx
  by_cases e : x = v
  · exact False.elim (h (e ▸ hx))
  · simp [e]

/-- The executable Paterson guard compares precisely the written
unnamed input weight, each variable's ordinary occurrence count, and
disjointness of ordinary input names from generated output-only names. -/
theorem check_paterson_exact632 (d : Impl2) (w : Where2) :
    checkPaterson d w = true ↔ Paterson d.heads w.args (whereGeneratedNames d) := by
  let ins := w.args.flatMap Pat.vars
  let pat := d.heads.flatMap Pat.vars
  have contain (v : String) : ins.contains v = false ↔ v ∉ ins := by
    rw [← List.contains_iff_mem]
    cases ins.contains v <;> simp
  change ((decide ((w.args.map Pat.weight).sum < (d.heads.map Pat.weight).sum) &&
    ins.all (fun v => decide ((ins.filter (· == v)).length ≤ (pat.filter (· == v)).length))) &&
    (whereGeneratedNames d).all (fun v => !ins.contains v)) = true ↔ _
  simp only [Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,Bool.not_eq_true',
    contain,Paterson]
  change (((w.args.map Pat.weight).sum < (d.heads.map Pat.weight).sum) ∧
    (∀ v ∈ ins,(ins.filter (· == v)).length ≤ (pat.filter (· == v)).length)) ∧
    (∀ v ∈ whereGeneratedNames d,v ∉ ins) ↔ _
  constructor
  · rintro ⟨⟨weight,count⟩,nog⟩
    refine ⟨weight,?_,nog⟩
    intro v
    by_cases h : v ∈ ins
    · exact count v h
    · rw [count_zero_when_absent _ h]
      exact Nat.zero_le _
  · rintro ⟨weight,counts,nog⟩
    exact ⟨⟨weight,fun v _ => counts v⟩,nog⟩

/-- Isolated proposal: a named where output must point to exactly one
written associated member. The original validator is unchanged. -/
def validateWhereUnique632 (f : Source2) (d : Impl2) (w : Where2) : Bool :=
  match getRole2 f w.role with
  | none => false
  | some (_,r) => r.arity == w.args.length && checkPaterson d w &&
    w.named.elim true (fun (n,_) => (getMember r.declaration n).isSome)

private theorem member_some_iff (r : Role629) (n : String) :
    (getMember r n).isSome = true ↔ ∃ k df,MemberWritten r n k df := by
  cases h : getMember r n with
  | none =>
    constructor
    · simp
    · intro ⟨i,d,w⟩
      have a := (member_lookup_iff r n i d).mpr w
      rw [h] at a
      contradiction
  | some kd =>
    obtain ⟨i,d⟩ := kd
    exact ⟨fun _ => ⟨i,d,(member_lookup_iff r n i d).mp h⟩,fun _ => rfl⟩

/-- Every named binding from the isolated validator really identifies one
written member; the converse constructs it without a prior validation. -/
theorem validate_where_unique_exact632 (f : Source2) (d : Impl2) (w : Where2) :
    validateWhereUnique632 f d w = true ↔ RawWhereWritten f d w := by
  unfold validateWhereUnique632 RawWhereWritten
  cases h : getRole2 f w.role with
  | none =>
    constructor
    · simp
    · rintro ⟨⟨i,r,wr,_,_⟩,_⟩
      have a := (multiRole_lookup_iff f w.role i r).mpr wr
      rw [h] at a
      contradiction
  | some ir =>
    obtain ⟨i,r⟩ := ir
    have auth := (multiRole_lookup_iff f w.role i r).mp h
    have named : w.named.elim true (fun (n,_) => (getMember r.declaration n).isSome) = true ↔
        (∀ n e,w.named = some (n,e) → ∃ k df,MemberWritten r.declaration n k df) := by
      cases nw : w.named with
      | none => simp
      | some p =>
        obtain ⟨n,x⟩ := p
        simp only [Option.elim_some,Option.some.injEq,Prod.mk.injEq]
        exact ⟨fun hv _ _ eq => eq.1 ▸ (member_some_iff _ _).mp hv,
          fun hv => (member_some_iff _ _).mpr (hv n x ⟨rfl,rfl⟩)⟩
    simp only [Bool.and_eq_true,beq_iff_eq,check_paterson_exact632,named]
    constructor
    · rintro ⟨⟨arity,pat⟩,members⟩
      exact ⟨⟨i,r,auth,arity.symm,members⟩,pat⟩
    · rintro ⟨⟨j,s,orig,a,m⟩,pat⟩
      have eq := Prod.mk.inj (Option.some.inj (h.symm.trans ((multiRole_lookup_iff f w.role j s).mpr orig)))
      rcases eq with ⟨rfl,rfl⟩
      exact ⟨⟨a.symm,pat⟩,m⟩

end Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi
