import Yulang.GeneralDeclarativeI65I74SurfaceA2I119RosterRole623

namespace Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119

private theorem hit_eq_of_iff623 (p q : Bool)
    (h : p = true ↔ q = true) : p = q :=
  Bool.eq_iff_iff.mpr h

private theorem list_head_true623 (h : Head) :
    (match h with | .listVar _ => true | _ => false) = true ↔ ∃ v, h = .listVar v := by
  cases h <;> simp

theorem scanned_seat_iff_declared623 (f : File) (n : Need) (i : Nat) (s : Seat) :
    scanSeat f n i = some s ↔ s.owner = i ∧ DeclaredSeat f n s := by
  constructor
  · intro h
    unfold scanSeat at h
    cases hp : f[i]? with
    | none => simp [hp] at h
    | some row =>
      cases row <;> simp only [hp,Option.bind_eq_bind,Option.bind_some] at h <;> try contradiction
      case impl d =>
        cases n with
        | root m =>
          obtain ⟨r,hr,hb⟩ := Option.bind_eq_some_iff.mp h
          by_cases hm : r.method = m
          · simp [hm,Option.pure_def] at hb
            subst s
            exact ⟨rfl,d,hp,rfl,
              ⟨r,(role_lookup_matches_authored_position623 f d.role r).mp hr,hm⟩,
              list_head_true623 d.head⟩
          · simp [hm] at hb
        | child r v =>
          by_cases hd : d.role = r
          · simp [hd,Option.pure_def] at h
            subst s
            exact ⟨rfl,d,hp,rfl,hd,by simp⟩
          · simp [hd] at h
        | next m v =>
          obtain ⟨r,hr,hb⟩ := Option.bind_eq_some_iff.mp h
          by_cases hm : r.method = m
          · simp [hm,Option.pure_def] at hb
            subst s
            exact ⟨rfl,d,hp,rfl,
              ⟨r,(role_lookup_matches_authored_position623 f d.role r).mp hr,hm⟩,by simp⟩
          · simp [hm] at hb
  · rintro ⟨hs,d,hd,hv,hn⟩
    subst i
    unfold ImpAt at hd
    unfold scanSeat
    simp only [hd,Option.bind_eq_bind,Option.bind_some]
    have hshape : (⟨s.owner,rowOffset f s.owner,s.hit⟩ : Seat) = s := by cases s; simp_all
    cases n with
    | root m =>
      obtain ⟨⟨r,hr,hm⟩,hit⟩ := hn
      rw [(role_lookup_matches_authored_position623 f d.role r).mpr hr]
      simp only [Option.bind_some,hm,bne_self_eq_false,Bool.false_eq_true,ite_false,Option.pure_def]
      cases hn : d.head with
      | named x =>
        have hh : s.hit = false := by cases sh:s.hit <;> simp_all
        simpa [hn,hh] using congrArg some hshape
      | listVar v =>
        have hh : s.hit = true := hit.mpr ⟨v,hn⟩
        simpa [hn,hh] using congrArg some hshape
    | child r v =>
      obtain ⟨hr,hit⟩ := hn
      simp only [hr,bne_self_eq_false,Bool.false_eq_true,ite_false,Option.pure_def]
      rw [hit_eq_of_iff623 _ _ ((by simp : (d.head == .named v) = true ↔ d.head = .named v).trans hit.symm),hshape]
    | next m v =>
      obtain ⟨⟨r,hr,hm⟩,hit⟩ := hn
      rw [(role_lookup_matches_authored_position623 f d.role r).mpr hr]
      simp only [Option.bind_some,hm,bne_self_eq_false,Bool.false_eq_true,ite_false,Option.pure_def]
      rw [hit_eq_of_iff623 _ _ ((by simp : (d.head == .named v) = true ↔ d.head = .named v).trans hit.symm),hshape]

theorem roster_matches_authored_order623 (f : File) (n : Need) :
    OrderedExact f n (roster f n) := by
  unfold OrderedExact roster
  constructor
  · apply List.pairwise_lt_range.filterMap (scanSeat f n)
    intro i j lt a ha b hb
    have ai := ((scanned_seat_iff_declared623 f n i a).mp ha).1
    have bj := ((scanned_seat_iff_declared623 f n j b).mp hb).1
    simpa [ai,bj] using lt
  · intro s
    rw [List.mem_filterMap]
    constructor
    · rintro ⟨i,_,hi⟩
      exact ((scanned_seat_iff_declared623 f n i s).mp hi).2
    · intro h
      have ⟨d,hd,_,_⟩ := h
      have bound := (List.getElem?_eq_some_iff.mp hd).choose
      exact ⟨s.owner,List.mem_range.mpr bound,(scanned_seat_iff_declared623 f n s.owner s).mpr ⟨rfl,h⟩⟩

/-- The order check is essential: equal owner numbers cannot represent
two different positive seats in an ordered tape. -/
theorem selection_matches_authored_wins623 {f : File} {n : Need} {ts : List Seat}
    (hx : OrderedExact f n ts) (i : Nat) : selected ts = some i ↔ Wins f n i := by
  let positive := ts.filter Seat.hit
  have mem_pos (b : Seat) : b ∈ positive ↔ DeclaredSeat f n b ∧ b.hit = true := by
    rw [show positive = ts.filter Seat.hit from rfl,List.mem_filter,hx.2]
  have pair : positive.Pairwise (fun a b => a.owner < b.owner) :=
    hx.1.filter _
  have read_sel : selected ts = (match positive with | [b] => some b.owner | _ => none) := rfl
  rw [read_sel]
  constructor
  · intro h
    cases eq : positive with
    | nil => rw [eq] at h; contradiction
    | cons a tl =>
      cases tl with
      | nil =>
        have owner : a.owner = i := by simpa [eq] using h
        have ah := (mem_pos a).mp (by simp [eq])
        refine ⟨⟨a,ah.1,owner,ah.2⟩,?_⟩
        intro b bh bt
        have bm := (mem_pos b).mpr ⟨bh,bt⟩
        rw [eq,List.mem_singleton] at bm
        simpa [bm] using owner
      | cons b t => rw [eq] at h; contradiction
  · rintro ⟨⟨a,ha,ai,ah⟩,hu⟩
    have am := (mem_pos a).mpr ⟨ha,ah⟩
    cases eq : positive with
    | nil => simp [eq] at am
    | cons b tl =>
      cases tl with
      | nil =>
        have ba : a = b := by simpa [eq] using am
        simpa [eq,ba] using ai
      | cons c etc =>
        rw [eq] at pair
        have bb := (mem_pos b).mp (by simp [eq])
        have cc := (mem_pos c).mp (by simp [eq])
        have lt := (List.pairwise_cons.mp pair).1 c (by simp)
        rw [hu b bb.1 bb.2,hu c cc.1 cc.2] at lt
        exact (Nat.lt_irrefl i lt).elim

theorem selected_roster_matches_source623 (f : File) (n : Need) (i : Nat) :
    selected (roster f n) = some i ↔ Wins f n i :=
  selection_matches_authored_wins623 (roster_matches_authored_order623 f n) i


/-- An ordered roster is determined by its authored seats; duplicate
seats or reorderings are not interchangeable. -/
private theorem strict_owner_list_ext623 (left right : List Seat)
    (hl : left.Pairwise (fun a b => a.owner < b.owner))
    (hr : right.Pairwise (fun a b => a.owner < b.owner))
    (hm : ∀ a, a ∈ left ↔ a ∈ right) : left = right := by
  induction left generalizing right with
  | nil =>
    cases right with
    | nil => rfl
    | cons r rs => have := (hm r).mpr (by simp); contradiction
  | cons l ls ih =>
    cases right with
    | nil => have := (hm l).mp (by simp); contradiction
    | cons r rs =>
      have hlt := List.pairwise_cons.mp hl
      have hrt := List.pairwise_cons.mp hr
      have lr := (hm l).mp (by simp)
      have rl := (hm r).mpr (by simp)
      have eq : l = r := by
        apply Classical.byContradiction
        intro ne
        have lt := hrt.1 l (Or.resolve_left (List.mem_cons.mp lr) ne)
        have gt := hlt.1 r (Or.resolve_left (List.mem_cons.mp rl) (Ne.symm ne))
        exact (Nat.lt_asymm lt gt)
      subst r
      congr 1
      apply ih _ hlt.2 hrt.2
      intro b
      constructor
      · intro mem
        have ne : b ≠ l := fun e => (Nat.lt_irrefl _ (e ▸ hlt.1 b mem))
        exact Or.resolve_left (List.mem_cons.mp ((hm b).mp (List.mem_cons_of_mem _ mem))) ne
      · intro mem
        have ne : b ≠ l := fun e => (Nat.lt_irrefl _ (e ▸ hrt.1 b mem))
        exact Or.resolve_left (List.mem_cons.mp ((hm b).mpr (List.mem_cons_of_mem _ mem))) ne

theorem authored_exact_tape_is_the_roster623 (f : File) (n : Need) (ts : List Seat) :
    OrderedExact f n ts ↔ ts = roster f n := by
  constructor
  · intro h
    have r := roster_matches_authored_order623 f n
    exact strict_owner_list_ext623 _ _ h.1 r.1 (fun a => (h.2 a).trans (r.2 a).symm)
  · rintro rfl
    exact roster_matches_authored_order623 f n


end Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119
