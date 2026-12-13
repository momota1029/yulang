import Fresh.UnionHeadEval

/-! Permuting declarations preserves complete entry records, not only
    the existence of a typing solution. -/
namespace Fresh.Interval.UnionFlow.Returns.Module
open Specialize (key)
variable {d : Defs} {ds : Catalog} {xs ys : List Nat}

theorem edges_mono (sub : xs ⊆ ys) :
    (mk xs d ds).deps.graph ⊆ (mk ys d ds).deps.graph := by
  intro e mem
  obtain ⟨c,h,rfl⟩ := List.mem_map.mp mem
  obtain ⟨i,dec,call⟩ := List.mem_flatMap.mp h
  exact List.mem_map.mpr ⟨c,List.mem_flatMap.mpr ⟨i,sub dec,call⟩,rfl⟩

theorem members_mono (sub : xs ⊆ ys) (i) :
    (mk xs d ds).deps.members i ⊆ (mk ys d ds).deps.members i := by
  intro j mem
  obtain ⟨dec,fwd,back⟩ := (Scc.Program.members_exact ..).mp mem
  exact (Scc.Program.members_exact ..).mpr ⟨sub dec,
    fwd.mono (edges_mono sub),back.mono (edges_mono sub)⟩

theorem group_congr {r s} (same : ∀ k, k ∈ xs ↔ k ∈ ys) :
    GroupTyped ds d xs r s ↔ GroupTyped ds d ys r s := by
  have eq : localUse ds d xs r s = localUse ds d ys r s := by
    funext f k a b
    simp only [localUse,same]
  simp only [GroupTyped,eq,same,d.demands.congr xs same]

theorem solution_congr (same : ∀ k, k ∈ xs ↔ k ∈ ys) (rel) :
    (mk xs d ds).Solution rel ↔ (mk ys d ds).Solution rel := by
  have law (j) : (mk xs d ds).Law rel j ↔ (mk ys d ds).Law rel j := by
    have mem (k) : k ∈ (mk xs d ds).deps.members j ↔ k ∈ (mk ys d ds).deps.members j :=
      ⟨fun h => members_mono (fun {n} => (same n).mp) j h,
       fun h => members_mono (fun {n} => (same n).mpr) j h⟩
    simp only [Law,group_congr mem]
  simp only [Solution,same,law]

theorem supports_congr (same : ∀ k, k ∈ xs ↔ k ∈ ys) (i k a r) :
    (mk xs d ds).Supports i k a r ↔ (mk ys d ds).Supports i k a r := by
  simp only [Supports,Closed,same,solution_congr same]


def lookup (m : Module) (i : Nat) (a : Base) :=
  (compile m).bind fun file => (load file).read (key i a)

theorem lookup_exact (m : Module) (i k a r) :
    m.Supports i k a r ↔ ∃ e, m.lookup i a = some e ∧ e.Offers k r := by
  constructor
  · intro h
    have valid : m.Valid := by
      obtain ⟨closed,_,rel,sol,_⟩ := h
      exact ⟨closed,rel,sol⟩
    obtain ⟨file,ok⟩ := m.complete.mpr valid
    simpa only [lookup,ok,Option.bind_some] using (m.exact_entry ok ..).mp h
  · rintro ⟨e,hit,ty⟩
    obtain ⟨file,ok,h⟩ := Option.bind_eq_some_iff.mp hit
    exact (m.exact_entry ok ..).mpr ⟨e,h,ty⟩

theorem lookup_form {m : Module} {i a e} (h : m.lookup i a = some e) :
    ∃ k qs, e = pack m.catalog (m.defs i) k qs a := by
  obtain ⟨file,ok,hit⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨b,_,rfl⟩ := Option.map_eq_some_iff.mp ok
  rw [lookup_entry] at hit
  split at hit <;> try contradiction
  obtain ⟨⟨k,qs⟩,_,eq⟩ := Option.bind_eq_some_iff.mp hit
  dsimp only at eq
  split at eq
  · exact ⟨k,qs,(Option.some.inj eq).symm⟩
  contradiction

theorem pack_equal (ds d k l q u a)
    (eq : ∀ o r, (pack ds d k q a).Offers o r ↔ (pack ds d l u a).Offers o r) :
    pack ds d k q a = pack ds d l u a := by
  have b := (eq k (pack ds d k q a).row).mp ⟨rfl,fun _ _ => id⟩
  have e : l = k := b.1
  subst l
  have f := (eq k (pack ds d k u a).row).mpr ⟨rfl,fun _ _ => id⟩
  unfold pack
  congr 1
  apply List.map_congr_left
  intro j m
  apply congrArg (Prod.mk j)
  have same (x) := (packed_row ds d k q a j x).symm.trans
    ((Iff.intro (f.2 j x) (b.2 j x)).trans (packed_row ds d k u a j x))
  unfold bits
  congr 1
  funext x
  apply Bool.eq_iff_iff.mpr
  simpa only [m,true_and,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq] using same x

theorem reorder (same : ∀ k, k ∈ xs ↔ k ∈ ys) (d ds i a) :
    (mk xs d ds).lookup i a = (mk ys d ds).lookup i a := by
  have eq (k r) := ((mk xs d ds).lookup_exact i k a r).symm.trans
    ((supports_congr same i k a r).trans ((mk ys d ds).lookup_exact i k a r))
  cases l : (mk xs d ds).lookup i a <;> cases b : (mk ys d ds).lookup i a <;>
    simp only [l,b,Option.some.injEq,exists_eq_left',reduceCtorEq,false_and,exists_false] at eq
  · rfl
  · rename_i e
    exact False.elim ((eq e.kind e.row).mpr ⟨rfl,fun _ _ => id⟩)
  · rename_i e
    exact False.elim ((eq e.kind e.row).mp ⟨rfl,fun _ _ => id⟩)
  · obtain ⟨k,q,rfl⟩ := lookup_form l
    obtain ⟨j,u,rfl⟩ := lookup_form b
    exact congrArg some (pack_equal ds (d i) k j q u a eq)

theorem valid_congr (same : ∀ k, k ∈ xs ↔ k ∈ ys) :
    (mk xs d ds).Valid ↔ (mk ys d ds).Valid := by
  simp only [Valid,Closed,same,solution_congr same]

end Fresh.Interval.UnionFlow.Returns.Module
