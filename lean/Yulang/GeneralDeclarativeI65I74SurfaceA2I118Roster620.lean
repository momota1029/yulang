import Yulang.GeneralDeclarativeI65I74SurfaceA2I118Goal620

namespace Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I118
open SurfaceA1Goal570 (Located)

theorem read_impl_iff_written_impl {f : File2} {i : Nat} {a : Located Row} {d : Impl} :
    readImpl f i = some (a,d) ↔ WrittenImplAt f i a d := by
  cases h : f.rows[i]? with
  | none => simp [readImpl,WrittenImplAt,h]
  | some b =>
    constructor
    · intro hit
      cases hb : b.value.base <;> simp [readImpl,h,hb,Prod.mk.injEq] at hit
      obtain ⟨rfl,rfl⟩ := hit
      exact ⟨h,hb⟩
    · rintro ⟨eq,tag⟩
      have ab := Option.some.inj (h.symm.trans eq)
      subst b
      simp [readImpl,h,tag]

private theorem role_mem_iff_position {f : File2} {r : Role} :
    r ∈ roles f.base ↔ ∃ i, atStmt f.base i = some (.role r) := by
  unfold roles
  rw [List.mem_filterMap]
  constructor
  · rintro ⟨a,mem,eq⟩
    obtain ⟨i,hi,read⟩ := List.getElem_of_mem mem
    have ha : f.base.rows[i]? = some a := List.getElem?_eq_some_iff.mpr ⟨hi,read⟩
    refine ⟨i,?_⟩
    cases hv : a.value <;> simp_all [atStmt]
  · rintro ⟨i,hi⟩
    cases hr : f.base.rows[i]? with
    | none => simp [atStmt,hr] at hi
    | some a =>
      have h : a.value = .role r := by simpa [atStmt,hr] using hi
      exact ⟨a,List.mem_of_getElem? hr,by simp [h]⟩

private theorem owns_method_iff_position {f : File2} {d : Impl} {method : String} :
    (roles f.base).any (fun r => r.name == d.role && r.method == method) = true ↔
      ∃ i r, atStmt f.base i = some (.role r) ∧ r.name = d.role ∧ r.method = method := by
  simp only [List.any_eq_true,Bool.and_eq_true,beq_iff_eq,role_mem_iff_position]
  constructor
  · rintro ⟨r,⟨i,h⟩,a,b⟩
    exact ⟨i,r,h,a,b⟩
  · rintro ⟨i,r,h,a,b⟩
    exact ⟨r,⟨i,h⟩,a,b⟩

private theorem scan_seat_keeps_row {f : File2} {g : Demand} {i : Nat} {m : SeatMark}
    (h : scanMark f g i = some m) : m.owner = i := by
  cases hr : readImpl f i with
  | none => simp [scanMark,hr] at h
  | some p =>
    obtain ⟨a,d⟩ := p
    cases g with
    | root method =>
      cases he : d.head <;>
        simp [scanMark,hr,he] at h <;>
        exact (congrArg SeatMark.owner h.2).symm
    | child role item =>
      simp [scanMark,hr] at h
      exact (congrArg SeatMark.owner h.2).symm

theorem scan_at_owner_iff_source_seat {f : File2} {g : Demand} {m : SeatMark} :
    scanMark f g m.owner = some m ↔ AtSeat f g m := by
  cases m with
  | mk i ord bit =>
    cases h : readImpl f i with
    | none =>
      have no : ¬ AtSeat f g ⟨i,ord,bit⟩ := by
        rintro ⟨a,d,at',_⟩
        have impossible := read_impl_iff_written_impl.mpr at'
        rw [h] at impossible
        cases impossible
      simp [scanMark,h,no]
    | some p =>
      obtain ⟨a,d⟩ := p
      have original := read_impl_iff_written_impl.mp h
      have unique : ∀ a' d', WrittenImplAt f i a' d' → a'=a ∧ d'=d := by
        intro a' d' hit
        have eq := Option.some.inj ((read_impl_iff_written_impl.mpr hit).symm.trans h)
        exact Prod.mk.inj eq
      have hh : ∀ (P : Impl → Prop), (∃ a' d', WrittenImplAt f i a' d' ∧ P d') ↔ P d := by
        intro P
        constructor
        · rintro ⟨a',d',at',p⟩
          exact (unique a' d' at').2 ▸ p
        · exact fun p => ⟨a,d,original,p⟩
      cases g with
      | root method =>
        have ex := @owns_method_iff_position f d method
        simp only [scanMark,h,Option.bind_eq_bind,Option.bind_some,AtSeat,hh]
        by_cases test : ((roles f.base).any fun r => r.name == d.role && r.method == method) = true
        · have own := ex.mp test
          cases d.head <;> cases bit <;> simp [test,own,eq_comm (a := I116.priorImplCount f.base i)]
        · have own := mt ex.mpr test
          simp [test,own]
      | child role item =>
        have eqtest : (d.role == role) = true ↔ d.role = role := beq_iff_eq
        simp only [scanMark,h,Option.bind_eq_bind,Option.bind_some,AtSeat,hh,eqtest]
        by_cases own : d.role = role
        · cases bit <;> simp [own, eq_comm (a := I116.priorImplCount f.base i)]
        · simp [own]

theorem ordered_original_tape_is_exact (f : File2) (g : Demand) : ExactTape f g (tape f g) := by
  constructor
  · apply List.Pairwise.filterMap (scanMark f g) _ List.pairwise_lt_range
    intro i j ij a hi b hj
    rwa [scan_seat_keeps_row hi,scan_seat_keeps_row hj]
  · intro m
    constructor
    · intro mem
      obtain ⟨i,_,row⟩ := List.mem_filterMap.mp mem
      rw [←scan_seat_keeps_row row] at row
      exact scan_at_owner_iff_source_seat.mp row
    · intro real
      have existsFor : m.owner < f.rows.length := by
        obtain ⟨a,_,⟨h,_⟩,_,_⟩ := real
        exact (List.getElem?_eq_some_iff.mp h).choose
      exact List.mem_filterMap.mpr ⟨m.owner,List.mem_range.mpr existsFor,
        scan_at_owner_iff_source_seat.mpr real⟩

theorem tape_reconstructs_the_three_source_rosters (f : File2) (method item : String) (l r : Where) :
    ExactTape f (.root method) (tape f (.root method)) ∧
    ExactTape f (.child l.role item) (tape f (.child l.role item)) ∧
    ExactTape f (.child r.role item) (tape f (.child r.role item)) :=
  ⟨ordered_original_tape_is_exact ..,ordered_original_tape_is_exact ..,ordered_original_tape_is_exact ..⟩

theorem executable_winner_iff_source_winner {f : File2} {g : Demand} {i : Nat} :
    winner (tape f g) = some i ↔ SourceWinner f g i := by
  let ts := tape f g
  have exactTape := ordered_original_tape_is_exact f g
  have predicate : ∀ m, m ∈ ts.filter SeatMark.hit ↔ AtSeat f g m ∧ m.hit = true := fun m =>
    List.mem_filter.trans (and_congr (exactTape.2 m) Iff.rfl)
  have ordered := exactTape.1.filter SeatMark.hit
  cases hf : ts.filter SeatMark.hit with
  | nil =>
    have no (x : SeatMark) : ¬(AtSeat f g x ∧ x.hit = true) :=
      fun h => by simpa [hf] using (predicate x).mpr h
    constructor
    · intro h
      change (match ts.filter SeatMark.hit with | [m] => some m.owner | _ => none) = some i at h
      rw [hf] at h
      cases h
    · rintro ⟨⟨m,_,yes,at'⟩,_⟩
      exact (no m ⟨at',yes⟩).elim
  | cons m ms =>
    have hm : AtSeat f g m ∧ m.hit = true := (predicate m).mp (by simp [hf])
    cases ms with
    | nil =>
      constructor
      · intro h
        have x : m.owner = i := by simpa [winner,← show ts = tape f g from rfl,hf] using h
        refine ⟨⟨m,x,hm.2,hm.1⟩,?_⟩
        intro n at' yes
        have eq : n = m := by simpa [hf] using (predicate n).mpr ⟨at',yes⟩
        exact eq ▸ x
      · intro h
        simpa [winner,← show ts = tape f g from rfl,hf] using h.2 m hm.1 hm.2
    | cons n ns =>
      have hn : AtSeat f g n ∧ n.hit = true := (predicate n).mp (by simp [hf])
      constructor
      · intro h
        simp [winner,← show ts = tape f g from rfl,hf] at h
      · intro h
        have lt : m.owner < n.owner := (List.pairwise_cons.mp (hf ▸ ordered)).1 n (by simp)
        have he := (h.2 m hm.1 hm.2).trans (h.2 n hn.1 hn.2).symm
        exact (Nat.ne_of_lt lt he).elim

end Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I118
