import Fresh.IntervalQualifiedCache

/-!
An independent finite derivation for complete plans. Progress supplies
a bound from the input itself. Neither the judgment nor the interface
takes a number of rounds.
-/
namespace Fresh.Interval.Scc.Constrained

inductive Resolves (g : Group) (sc : Scopes) : Selection → List Dot → Selection → Prop where
  | done {s} : (s.program g).Closed → Resolves g sc s [] s
  | step {s ds st final} : (s.program g).Closed → ds ≠ [] → Move g sc s ds st →
      Resolves g sc st.1 st.2 final → Resolves g sc s ds final

private def run (g : Group) (sc : Scopes) : Nat → Selection → List Dot → Cache → Option Selection
  | 0, _, _, _ => none
  | n+1, s, ds, a =>
    if (s.program g).closed then
      if ds.isEmpty then some s
      else
        let saved := (s.program g).warm ds a
        (next g sc s ds saved).bind fun st => run g sc n st.1 st.2 saved
    else none

def select (g : Group) (sc : Scopes) := run g sc (g.dots.length + 1) {} g.dots []

variable {g : Group} {sc : Scopes} {s final : Selection} {ds : List Dot} {n : Nat}

private theorem run_exact {a} (enough : ds.length < n) (built : (s.program g).Built a)
    (clean : Clean a ds) :
    run g sc n s ds a = some final ↔ Resolves g sc s ds final := by
  induction n generalizing s ds a with
  | zero => exact False.elim (Nat.not_lt_zero _ enough)
  | succ n ih =>
    rw [run]
    constructor
    · intro h
      split at h
      · rename_i closed
        have ok := (Program.closed_exact _).mp closed
        split at h
        · rename_i nil
          obtain rfl := List.isEmpty_iff.mp nil
          cases h; exact .done ok
        · rename_i more
          have ne := mt List.isEmpty_iff.mpr more
          obtain ⟨st,step,tail⟩ := Option.bind_eq_some_iff.mp h
          have ready := Program.warm_exact ok built clean
          have move := (next_exact ok ready _).mp step
          obtain ⟨prior,left⟩ := move.advance ready.built ready.clean
          exact .step ok ne move ((ih (Nat.lt_of_lt_of_le (move.progress ne)
            (Nat.le_of_lt_succ enough)) prior left).mp tail)
      · contradiction
    · intro h
      cases h with
      | done ok => simp [(Program.closed_exact _).mpr ok]
      | step ok ne move tail =>
        have lt := Nat.lt_of_lt_of_le (move.progress ne) (Nat.le_of_lt_succ enough)
        have ready := Program.warm_exact ok built clean
        obtain ⟨prior,left⟩ := move.advance ready.built ready.clean
        rw [ite_eq_left ((Program.closed_exact _).mpr ok),ite_eq_right (mt List.isEmpty_iff.mp ne)]
        dsimp only
        rw [(next_exact ok ready _).mpr move,Option.bind_some]
        exact (ih lt prior left).mpr tail

theorem select_exact (g sc final) :
    select g sc = some final ↔ Resolves g sc {} g.dots final :=
  run_exact (Nat.lt_succ_self _) .nil (fun _ _ h => by contradiction)

theorem Resolves.unique (h : Resolves g sc {} g.dots s)
    (other : Resolves g sc {} g.dots final) : s = final :=
  Option.some.inj (((select_exact _ _ _).mpr h).symm.trans ((select_exact _ _ _).mpr other))

theorem Resolves.closed (h : Resolves g sc s ds final) : (final.program g).Closed := by
  induction h with
  | done ok => exact ok
  | step _ _ _ _ ih => exact ih

theorem Resolves.preserve {a} (h : Resolves g sc s ds final)
    (built : (s.program g).Built a) (clean : Clean a ds) : (final.program g).Built a := by
  induction h with
  | done => exact built
  | step _ _ move _ ih =>
    obtain ⟨valid,left⟩ := move.advance built clean
    exact ih valid left

theorem Resolves.unchanged {a i} (h : Resolves g sc s ds final)
    (built : (s.program g).Built a) (clean : Clean a ds) (hit : Known a i) :
    fetch a i = fetch (final.program g).schedule i :=
  (h.preserve built clean).canonical h.closed hit

def Selection.sites (s : Selection) := s.plan.map Prod.fst ++ s.guards.map Guard.dot

theorem Move.partition {st} (h : Move g sc s ds st) :
    (st.1.sites ++ st.2).Perm (s.sites ++ ds) := by
  cases h with
  | @nominal b r _ =>
    simp only [Selection.sites,Selection.take,List.map_append,List.append_assoc]
    apply List.Perm.append_left
    rw [← List.append_assoc]
    exact (List.perm_append_comm.append_right _).trans
      (by rw [List.append_assoc]; exact r.partition.append_left _)
  | freeze _ _ fb =>
    simp only [Selection.sites,Selection.keep,List.map_append,fb.1,List.append_assoc]
    exact ((split_sites _ _ _ _).append_left _).append_left _

theorem Resolves.partition (h : Resolves g sc s ds final) :
    final.sites.Perm (s.sites ++ ds) := by
  induction h with
  | done => simp
  | step _ _ move _ ih => exact ih.trans move.partition

theorem Resolves.sites (h : Resolves g sc {} g.dots final) : final.sites.Perm g.dots :=
  h.partition

theorem Resolves.origin (h : Resolves g sc s ds final) {r} (mem : r ∈ final.guards) :
    r ∈ s.guards ∨ ∃ p todo, Fallback p todo g.registry sc r.dot r.action := by
  induction h with
  | done => exact .inl mem
  | step _ _ move _ ih =>
    rcases ih mem with m | old
    · cases move with
      | nominal => exact .inl m
      | freeze _ _ fb =>
        rcases List.mem_append.mp m with e | e
        · exact .inl e
        · exact .inr ⟨_,_,fb.2.1 _ e⟩
    · exact .inr old

theorem Resolves.registered (h : Resolves g sc s ds final) {d m} (mem : (d,m) ∈ final.plan) :
    (d,m) ∈ s.plan ∨ ∃ x, g.param m.target = .method m.owner d.site.key x := by
  induction h with
  | done => exact .inl mem
  | step _ _ move _ ih =>
    rcases ih mem with e | found
    · cases move with
      | freeze => exact .inl e
      | nominal round _ =>
        rcases List.mem_append.mp e with prev | new
        · exact .inl prev
        · obtain ⟨_,_,⟨decl,key,_⟩,_⟩ := round.selected new
          exact .inr (Group.registered decl key)
    · exact .inr found

theorem plain (g a) : Selection.program ⟨a,[]⟩ g = Online.stage g a := by
  have eq : Selection.bounds ⟨a,[]⟩ g = g.bounds := by
    funext i
    change (g.bounds i ++ []) ++ [] = g.bounds i
    simp
  simp [Selection.program,eq]

theorem Resolves.nominal {a z} (steps : Online.Resolves g a ds z) (sc : Scopes) :
    Resolves g sc ⟨a,[]⟩ ds ⟨z,[]⟩ := by
  induction steps with
  | done ok => exact .done (by rw [plain]; exact ok)
  | @step acc ds b _ ok r more _ ih =>
    have ne : ds ≠ [] := by
      have size := r.partition.length_eq
      intro e
      rw [List.length_append,List.length_map,e,List.length_nil] at size
      have pos := List.length_pos_iff.mpr more
      omega
    rw [← plain] at ok r
    exact .step ok ne (.nominal r more) ih

end Fresh.Interval.Scc.Constrained
