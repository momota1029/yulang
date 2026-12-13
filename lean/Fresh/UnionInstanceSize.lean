import Fresh.UnionInstances
import Fresh.IntervalAmbientSize

/-! Count actual instructions in a generated file, not source-level
    function names. Both branch bodies count. Continuations are shared. -/
namespace Fresh.Interval.UnionFlow.Specialize

def words : Code → Nat
  | .ret | .stop => 1
  | .action p k => 1 + Action.words p + words k
  | .push _ k | .load _ k | .call _ k | .op _ k | .index _ k | .cast _ k | .display k => 1 + words k
  | .save _ b k => 1 + words b + words k
  | .test a b k => 1 + words a + words b + words k

def count (file : Image) := (file.map fun x => words x.2.code).sum

theorem emitted_size (e : Expr) (k : Code) :
    words (emit e k) ≤ 3 * e.nodes + words k := by
  induction e generalizing k with
  | lit | read => simp [words,emit,Expr.nodes]
  | action => simp only [words,emit,Expr.nodes,Action.emitted_size]; omega
  | bind i a b ia ib =>
    have l := ia (.save i (emit b .ret) k)
    have r := ib .ret
    simp only [emit,Expr.nodes,words] at l r ⊢
    omega
  | call x i a ih =>
    have h := ih (.call i k)
    simp only [emit,Expr.nodes,words] at h ⊢; omega
  | binary x op a b ia ib =>
    have l := ia (emit b (.op op k))
    have r := ib (.op op k)
    simp only [emit,Expr.nodes,words] at l r ⊢; omega
  | branch x c a b ic ia ib =>
    have h := ic (.test (emit a .ret) (emit b .ret) k)
    have l := ia .ret
    have r := ib .ret
    simp only [emit,Expr.nodes,words] at h l r ⊢; omega
  | index x r a ih =>
    have h := ih (.index r k)
    simp only [emit,Expr.nodes,words] at h ⊢; omega
  | display x a ih =>
    have h := ih (.display k)
    simp only [emit,Expr.nodes,words] at h ⊢; omega
  | ascribe _ ks _ ih =>
    have h := ih (.cast (castTo ks) k)
    simp only [emit,Expr.nodes,words] at h ⊢; omega
  | cover _ _ _ ih =>
    have := ih k
    simp only [emit,Expr.nodes]; omega
  | abort x a ih =>
    have h := ih .stop
    simp only [emit,Expr.nodes,words] at h ⊢; omega

theorem request_unique {names} (h : List.Nodup names) : (requests names).Nodup := by
  induction names with
  | nil => simp [requests]
  | cons i xs ih =>
    obtain ⟨no,rest⟩ := List.nodup_cons.mp h
    rw [requests,List.flatMap_cons,List.nodup_append]
    refine ⟨by simp [atoms,Base.names],ih rest,?_⟩
    intro x hx y hy eq
    obtain ⟨a,_,rfl⟩ := List.mem_map.mp hx
    subst y
    exact no ((request_mem ..).mp hy)

theorem generated_unique (b d) {xs : List (Nat × Base)} (h : xs.Nodup) :
    ((generate b d xs).map Prod.fst).Nodup := by
  induction xs with
  | nil => simp [generate]
  | cons x xs ih =>
    obtain ⟨i,a⟩ := x
    obtain ⟨no,rest⟩ := List.nodup_cons.mp h
    have cons : generate b d ((i,a)::xs) =
        ((instanceOf b d i a).map (key i a,·)).toList ++ generate b d xs := by
      simp only [generate,List.filterMap_cons]
      cases instanceOf b d i a <;> rfl
    rw [cons]
    cases instanceOf b d i a with
    | none => exact ih rest
    | some e =>
      apply List.nodup_cons.mpr
      refine ⟨?_,ih rest⟩
      intro mem
      obtain ⟨p,hit,eq⟩ := List.mem_map.mp mem
      obtain ⟨⟨j,c⟩,fromXs,inst⟩ := List.mem_filterMap.mp hit
      obtain ⟨_,_,rfl⟩ := Option.map_eq_some_iff.mp inst
      obtain ⟨rfl,rfl⟩ := (key_eq ..).mp eq
      exact no fromXs

def weightOf (d : Defs) (i : Nat) := 3 * (d i).body.nodes + 1

theorem generated_bound (b d xs) (cost : Code → Nat) (w : Nat → Nat)
    (bound : ∀ i a, cost (emit (plan b (start (d i) a) (d i).body).body .ret) ≤ w i) :
    ((generate b d xs).map fun x => cost x.2.code).sum ≤ (xs.map fun x => w x.1).sum := by
  induction xs with
  | nil => simp [generate]
  | cons x xs ih =>
    obtain ⟨i,a⟩ := x
    simp only [generate,List.filterMap_cons,List.map_cons,List.sum_cons] at ih ⊢
    cases h : instanceOf b d i a with
    | none => exact Nat.le_trans ih (Nat.le_add_left ..)
    | some e =>
      obtain ⟨out,_,rfl⟩ := Option.map_eq_some_iff.mp h
      exact Nat.add_le_add (bound i a) ih

theorem generated_size (b d xs) :
    count (generate b d xs) ≤ (xs.map fun x => weightOf d x.1).sum := by
  apply generated_bound b d xs words (weightOf d)
  intro i a
  simpa only [size,words,weightOf] using
    emitted_size (plan b (start (d i) a) (d i).body).body .ret

theorem request_weights (w : Nat → Nat) (ns) :
    ((requests ns).map fun x => w x.1).sum =
      atoms.length * (ns.map w).sum ∧ (requests ns).length = atoms.length * ns.length := by
  induction ns with
  | nil => simp [requests]
  | cons i xs ih =>
    simp only [requests,List.flatMap_cons,List.map_append,List.sum_append,List.length_append,
      atoms,Base.names,List.length_cons,List.length_nil,List.map_cons,List.map_nil,
      List.sum_cons,List.sum_nil] at ih ⊢
    constructor <;> omega

theorem requested_size (d ns) :
    ((requests ns).map fun x => weightOf d x.1).sum =
      atoms.length * (ns.map (weightOf d)).sum ∧ (requests ns).length = atoms.length * ns.length :=
  request_weights _ _

theorem weight_sum (d) (ns : List Nat) : (ns.map (weightOf d)).sum =
    3 * volume d ns + ns.length := by
  induction ns with
  | nil => simp [volume]
  | cons i xs ih =>
    simp only [weightOf,volume,List.map_cons,List.sum_cons,List.length_cons] at ih ⊢
    omega

theorem finite {m file} (ok : compile m = some file) :
    (file.map Prod.fst).Nodup ∧ file.length ≤ atoms.length * m.names.length ∧
      count file ≤ (atoms.length * 3) * volume m.defs m.names + atoms.length * m.names.length := by
  obtain ⟨b,_,rfl⟩ := Option.map_eq_some_iff.mp ok
  obtain ⟨unique,bound⟩ := Scc.Program.distinct (weightOf m.defs) m.names
  refine ⟨generated_unique _ _ (request_unique unique),?_,?_⟩
  · refine Nat.le_trans (List.length_filterMap_le ..) ?_
    rw [(requested_size m.defs _).2]
    have h := (Scc.Program.distinct (fun _ => 1) m.names).2
    have ones (xs : List Nat) : (xs.map fun _ => 1).sum = xs.length := by
      induction xs with
      | nil => rfl
      | cons i xs ih => rw [List.map_cons,List.sum_cons,ih,List.length_cons,Nat.add_comm]
    simp only [ones] at h
    rw [show atoms.length = 5 from rfl]
    omega
  · refine Nat.le_trans (generated_size ..) ?_
    rw [(requested_size ..).1]
    simp only [weight_sum,show atoms.length = 5 from rfl] at bound ⊢
    omega

end Fresh.Interval.UnionFlow.Specialize
