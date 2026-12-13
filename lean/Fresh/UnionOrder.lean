import Fresh.UnionProgram

/-! With resolved ids held fixed, scheduling ties and repeated entries
    in the declaration index cannot affect acceptance, code or types. -/
namespace Fresh.Interval.UnionFlow
namespace Module
variable {d : Defs} {xs ys : List Nat}

theorem edges_mono (sub : xs ⊆ ys) :
    (mk xs d).deps.graph ⊆ (mk ys d).deps.graph := by
  intro e mem
  obtain ⟨c,h,rfl⟩ := List.mem_map.mp mem
  obtain ⟨i,dec,call⟩ := List.mem_flatMap.mp h
  exact List.mem_map.mpr ⟨c,List.mem_flatMap.mpr ⟨i,sub dec,call⟩,rfl⟩

theorem members_mono (sub : xs ⊆ ys) (i) :
    (mk xs d).deps.members i ⊆ (mk ys d).deps.members i := by
  intro j mem
  obtain ⟨dec,fwd,back⟩ := (Scc.Program.members_exact ..).mp mem
  exact (Scc.Program.members_exact ..).mpr ⟨sub dec,
    fwd.mono (edges_mono sub),back.mono (edges_mono sub)⟩

theorem group_congr {r s} (same : ∀ k, k ∈ xs ↔ k ∈ ys) :
    GroupTyped d xs r s ↔ GroupTyped d ys r s := by
  have eq : localUse d xs r s = localUse d ys r s := by
    funext f a b
    simp only [localUse,same]
  simp only [GroupTyped,eq,same]

theorem solution_congr (same : ∀ k, k ∈ xs ↔ k ∈ ys) (rel) :
    (mk xs d).Solution rel ↔ (mk ys d).Solution rel := by
  have law (j) : (mk xs d).Law rel j ↔ (mk ys d).Law rel j := by
    have mem (k) : k ∈ (mk xs d).deps.members j ↔ k ∈ (mk ys d).deps.members j :=
      ⟨fun h => members_mono (fun {n} => (same n).mp) j h,
       fun h => members_mono (fun {n} => (same n).mpr) j h⟩
    simp only [Law,group_congr mem]
  simp only [Solution,same,law]

theorem supports_congr (same : ∀ k, k ∈ xs ↔ k ∈ ys) (i a r) :
    (mk xs d).Supports i a r ↔ (mk ys d).Supports i a r := by
  simp only [Supports,Closed,same,solution_congr same]

theorem code_eq {m : Module} {i a p} (h : (m.build i a).program = some p) :
    p.code = lower m.defs := by
  have ok := (m.exact_result i a _).mpr ⟨p,h,fun _ => id⟩
  rw [m.projection ok.1 ok.2.1,compile] at h
  obtain ⟨_,_,rfl⟩ := Option.map_eq_some_iff.mp h
  rfl

theorem reorder (same : ∀ k, k ∈ xs ↔ k ∈ ys) (d : Defs) (i a) :
    ((mk xs d).build i a).program = ((mk ys d).build i a).program := by
  have vx := (mk xs d).verified i a
  have vy := (mk ys d).verified i a
  have both := vx.complete.trans ((exists_congr (supports_congr same i a)).trans vy.complete.symm)
  cases hx : ((mk xs d).build i a).program with
  | none =>
    cases hy : ((mk ys d).build i a).program with
    | none => rfl
    | some q =>
      obtain ⟨p,h⟩ := both.mpr ⟨_,hy⟩
      rw [hx] at h; contradiction
  | some p =>
    obtain ⟨q,hq⟩ := both.mp ⟨_,hx⟩
    have eq (r) := (vx.principal _ hx r).symm.trans
      ((supports_congr same i a r).trans (vy.principal _ hq r))
    have fwd := (eq _).mpr (fun _ => id)
    have back := (eq _).mp (fun _ => id)
    have types : p.returns = q.returns := funext fun k =>
      Bool.eq_iff_iff.mpr ⟨fwd k,back k⟩
    have codes := (code_eq hx).trans (code_eq hq).symm
    rw [hq]
    cases p; cases q
    simp only at types codes
    rw [codes,types]

end Module
end Fresh.Interval.UnionFlow
