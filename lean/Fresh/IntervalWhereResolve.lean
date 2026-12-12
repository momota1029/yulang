import Fresh.IntervalWhereRegistry

/-! Resolution is complete with one more level than the total size
    of the ground inputs. The caller supplies no search depth. -/
namespace Fresh.Interval.Where.Registry

theorem children_exact {f : Goal → Option Dictionary} {r : Registry} {xs : List Goal} {ys : List Dictionary}
    (ok : ∀ g ∈ xs, ∀ d, f g = some d ↔ r.Derives g d) :
    xs.mapM f = some ys ↔ xs.length = ys.length ∧
      ∀ pair ∈ xs.zip ys, r.Derives pair.1 pair.2 := by
  induction xs generalizing ys with
  | nil =>
    cases ys with
    | nil => simp
    | cons => exact ⟨fun h => by simp at h,fun h => False.elim (Nat.zero_ne_add_one _ h.1)⟩
  | cons x xs ih =>
    rw [List.forall_mem_cons] at ok
    cases ys with
    | nil =>
      rw [List.mapM_cons]
      constructor
      · cases f x <;> cases xs.mapM f <;> intro h <;> simp at h
      · exact fun h => False.elim (Nat.succ_ne_zero _ h.1)
    | cons y ys =>
      rw [List.mapM_cons]
      simp only [List.length_cons,Nat.succ.injEq,List.zip_cons_cons,
        List.forall_mem_cons,← ok.1 y]
      rw [and_left_comm,← ih ok.2]
      cases f x <;> cases xs.mapM f <;> simp

variable (r : Registry)

def search : Nat → Goal → Option Dictionary
  | 0, _ => none
  | n+1, g => (r.pick g).bind fun i =>
    let rule := r.rule i
    let σ := rule.head.env g
    ((rule.children σ).mapM (search n)).bind fun ds =>
      (rule.produce σ ds).map fun ys => .node i ys ds

def resolve (g : Goal) : Option Dictionary :=
  if r.check then r.search (g.mass+1) g else none

variable {r} {g : Goal} {n : Nat}

theorem search_exact (ok : r.Valid) (enough : g.mass < n) (d) :
    r.search n g = some d ↔ r.Derives g d := by
  induction n generalizing g d with
  | zero => exact False.elim (Nat.not_lt_zero _ enough)
  | succ n ih =>
    have children {i σ ds} (sel : r.Selected g i) (hit : (r.rule i).head.apply σ = g) :
        ((r.rule i).children σ).mapM (r.search n) = some ds ↔
        ((r.rule i).children σ).length = ds.length ∧
        ∀ pair ∈ ((r.rule i).children σ).zip ds, r.Derives pair.1 pair.2 :=
      children_exact fun _ m => ih (Nat.lt_of_lt_of_le
        (Rule.decreases (ok i sel.1.1) hit m) (Nat.le_of_lt_succ enough))
    rw [search]
    constructor
    · intro run
      obtain ⟨i,pick,next⟩ := Option.bind_eq_some_iff.mp run
      have sel := (r.pick_exact _ _).mp pick
      have hit := Pattern.canonical sel.1.2
      obtain ⟨ds,sub,out⟩ := Option.bind_eq_some_iff.mp next
      obtain ⟨len,all⟩ := (children sel hit).mp sub
      obtain ⟨ys,eq,rfl⟩ := Option.map_eq_some_iff.mp out
      exact .intro sel hit len all eq
    · rintro ⟨sel,hit,len,all,out⟩
      have valid := ok _ sel.1.1
      have eq := Pattern.recover hit
      rw [(r.pick_exact _ _).mpr sel,Option.bind_some]
      dsimp only
      rw [Rule.children_agree valid eq,(children sel hit).mpr ⟨len,all⟩,
        Option.bind_some,Rule.produce_agree valid eq,out]
      rfl

theorem resolve_exact (r : Registry) (g d) :
    r.resolve g = some d ↔ r.Valid ∧ r.Derives g d := by
  rw [resolve]
  cases e : r.check with
  | true =>
    have ok := r.check_exact.mp e
    simp only [ite_true,search_exact ok (Nat.lt_succ_self _),ok,true_and]
  | false =>
    have bad := mt r.check_exact.mpr (by simp [e])
    simp [bad]

theorem unique (ok : r.Valid) {d e} (a : r.Derives g d) (b : r.Derives g e) : d = e :=
  Option.some.inj (((r.resolve_exact _ _).mpr ⟨ok,a⟩).symm.trans
    ((r.resolve_exact _ _).mpr ⟨ok,b⟩))

theorem failure (ok : r.Valid) (g) : r.resolve g = none ↔ ¬ ∃ d, r.Derives g d := by
  simp only [← Option.not_isSome_iff_eq_none,Option.isSome_iff_exists,resolve_exact,ok,true_and]

end Fresh.Interval.Where.Registry
