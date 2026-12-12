import Fresh.IntervalMemoWalk

/-! One shared table across all roots. Failed visits retain their
    counters, but never return a partial assignment. -/
namespace Fresh.Interval.Rigid.Memo
open Refine Small

structure Pass where
  store : Store
  values : Option (List (I × Input))

def collect (v : Labels) (g : Graph) (st : Store) : List I → Pass
  | [] => ⟨st,some []⟩
  | a::as =>
    let r := visit v g [] st (start g a)
    match r.value with
    | none => ⟨r.store,none⟩
    | some x =>
      let more := collect v g r.store as
      ⟨more.store,more.values.map ((a,x)::·)⟩

def isHole : I → Bool
  | .hole _ => true
  | _ => false

def fixed (v : Labels) (g : Graph) :=
  g.ns.any (fun t => match t with | .field k _ => v k | _ => false)

def roots (v : Labels) (g : Graph) := if fixed v g then g.ns else g.ns.filter isHole

def scan (v : Labels) (g : Graph) := collect v g {} (roots v g)

def Pass.candidate (p : Pass) : Assignment :=
  fun i => ((p.values.getD []).lookup (.hole i)).getD .any

def emitted (v : Labels) (g : Graph) (xs : List I) :=
  xs.flatMap (fun a => (entry v g a).extra)

def results (v : Labels) (g : Graph) (xs : List I) :=
  xs.map (fun a => (a,(entry v g a).val))

variable {v : Labels} {g : Graph} {ρ : Assignment}

theorem collect_ok (sat : Sat v g.edges ρ) (xs : List I) {st : Store} (ok : st.Sound v g) :
    let p := collect v g st xs
    p.values = some (results v g xs) ∧
    ∀ e, e ∈ p.store.pending ↔ e ∈ st.pending ∨ e ∈ emitted v g xs := by
  induction xs generalizing st with
  | nil => simp [collect,results,emitted]
  | cons a as ih =>
    have h := success (start g a) (complete (a := a) sat) [] (by simp [Avoid]) ok
    obtain ⟨eq,mem⟩ := ih h.sound
    simp only [collect,h.done,eq,Option.map_some,results,List.map_cons,emitted,List.flatMap_cons]
    refine ⟨trivial,fun e => ?_⟩
    rw [mem,List.mem_append]
    constructor
    · rintro (m|m)
      · exact ((List.mem_append.mp (h.only m)).elim (fun l => .inr (.inl l)) Or.inl)
      · exact .inr (.inr m)
    · rintro (m|m|m)
      · exact .inl (h.keep m)
      · exact .inl (h.produced m)
      · exact .inr m

private theorem no_extra {s d} (h : Full v g s d) (off : fixed v g = false)
    (sub : s.hi ⊆ g.ns) : d.extra = [] := by
  have step (s neg) : (g.step s neg).hi ⊆ g.ns := fun _ m => (List.mem_filter.mp m).1
  induction h with
  | leaf => rfl
  | @field s k es r a eq child ih =>
    cases e : s.hi with
    | nil => simp [view,e] at eq
    | cons t ts =>
      cases t <;> simp [view,e] at eq
      rename_i l u
      have no : v l = false := by
        cases yes : v l
        · rfl
        have bad : fixed v g = true :=
          List.any_eq_true.mpr ⟨.field l u,sub (by simp [e]),yes⟩
        exact bad.symm.trans off
      simp [no] at eq
      obtain ⟨rfl,rfl,rfl⟩ := eq
      exact ih (step _ _)
  | @arr s _ _ a b eq _ _ ia ib =>
    cases e : s.hi with
    | nil => simp [view,e] at eq
    | cons t ts =>
      cases t <;> simp [view,e] at eq
      · split at eq <;> contradiction
      · obtain ⟨rfl,rfl⟩ := eq
        simp [arrowDraft,ia (step _ _),ib (step _ _)]

theorem pending (sat : Sat v g.edges ρ) (e) :
    e ∈ (scan v g).store.pending ↔ e ∈ (Rigid.scan v g).pending := by
  rw [scan,(collect_ok sat _ (by simp [Store.Sound])).2,Rigid.pending_iff]
  simp only [List.not_mem_nil,false_or,emitted,List.mem_flatMap,roots]
  split
  · rfl
  next no =>
    have empty (a : I) : (entry v g a).extra = [] :=
      no_extra (complete sat) (Bool.eq_false_iff.mpr no) (fun _ m => ((span_hi _ _ _).mp m).1)
    simp [empty]

theorem finished (sat : Sat v g.edges ρ) :
    (scan v g).values = some (results v g (roots v g)) :=
  (collect_ok sat _ (by simp [Store.Sound])).1

theorem candidate (sat : Sat v g.edges ρ) :
    (scan v g).candidate = (Rigid.scan v g).candidate := by
  funext i
  rw [Pass.candidate,finished sat,Option.getD_some]
  unfold roots Rigid.scan results
  generalize g.ns = xs
  induction xs with
  | nil => simp
  | cons a as ih =>
    by_cases eq : I.hole i = a
    · subst a; split <;> simp [List.filter_cons,isHole]
    have ne := beq_eq_false_iff_ne.mpr eq
    cases h : fixed v g <;> cases j : isHole a <;>
      simp [h,j,List.lookup_cons,ne] at ih ⊢ <;> exact ih

end Fresh.Interval.Rigid.Memo
