import Yulang.ReturnedVisibility

/-! The frame replay loop in Callback::body, before Window::visible.
Each frame has a delimiter identity and arbitrary attached data. Looking
up an identity returns the entire first entry's data, including its mask
and the snapshot of installed scopes. No equality on that data is used.

The input is a resolved chain of suspended snapshots, innermost first.
Construction of these snapshots and allocation of identities are separate.
The loop runs after the test for available credits. Actual snapshots
always carry a nonempty barrier group. -/
namespace Yulang.RestoredFrames

abbrev Frames (α : Type) := List (Nat × α)
abbrev History (α : Type) := List (List Nat × Frames α)

variable {α : Type}

def overlay (outside current : Frames α) : Frames α :=
  outside ++ current.filter (fun x => !(outside.map Prod.fst).contains x.1)

abbrev Pay := List Nat → List Nat → Option (List Nat)

def suffixPay (xs cs : List Nat) : Option (List Nat) :=
  if xs.isSuffixOf cs then some (cs.take (cs.length - xs.length)) else none

def restore (pay : Pay) : History α → List Nat → Frames α → History α × List Nat × Frames α
  | [], cs, current => ([], cs, current)
  | (xs, outside) :: gs, cs, current =>
    match pay xs cs with
    | none => ((xs, outside) :: gs, cs, current)
    | some left => restore pay gs left (overlay outside current)

def Unique (fs : Frames α) := (fs.map Prod.fst).Nodup

theorem overlay_unique (outside current : Frames α) (ho : Unique outside) (hc : Unique current) :
    Unique (overlay outside current) := by
  unfold Unique overlay
  rw [List.map_append, List.nodup_append]
  refine ⟨ho, hc.sublist (List.filter_sublist.map _), ?_⟩
  intro i hi j hj eq
  obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hj
  have h := (List.mem_filter.mp hp).2
  simp [← eq, hi] at h

theorem overlay_ids (outside current : Frames α) (i : Nat) :
    i ∈ (overlay outside current).map Prod.fst ↔
      i ∈ outside.map Prod.fst ∨ i ∈ current.map Prod.fst := by
  rw [overlay, List.map_append, List.mem_append]
  by_cases h : i ∈ outside.map Prod.fst
  · simp [h]
  · simp only [h, false_or, List.mem_map, List.mem_filter]
    constructor
    · rintro ⟨x, ⟨mem, _⟩, eq⟩
      exact ⟨x, mem, eq⟩
    · rintro ⟨x, mem, rfl⟩
      exact ⟨x, ⟨mem, by simp [h]⟩, rfl⟩

/-- Grouping adjacent overlays does not change even the order of frames. -/
theorem overlay_assoc (x y z : Frames α) :
    overlay x (overlay y z) = overlay (overlay x y) z := by
  rw [overlay, overlay, List.filter_append, ← List.append_assoc, List.filter_filter]
  change overlay x y ++ _ = overlay x y ++ _
  congr 1
  apply List.filter_congr
  intro p _
  apply Bool.eq_iff_iff.mpr
  simp [overlay_ids, and_comm]

private theorem lookup_filter (current : Frames α) (ids : List Nat) (i : Nat)
    (h : i ∉ ids) :
    (current.filter (fun x => !ids.contains x.1)).lookup i = current.lookup i := by
  induction current with
  | nil => rfl
  | cons x xs ih =>
    obtain ⟨j, data⟩ := x
    by_cases e : i = j
    · subst j
      simp [h]
    · have ne : (i == j) = false := by simp [e]
      cases hj : ids.contains j <;> simp only [List.filter_cons, hj, Bool.not_false, Bool.not_true,
        Bool.false_eq_true, ↓reduceIte, List.lookup, ne, ih]

theorem overlay_lookup (outside current : Frames α) (i : Nat) :
    (overlay outside current).lookup i = (outside ++ current).lookup i := by
  rw [overlay, List.lookup_append, List.lookup_append]
  cases h : outside.lookup i with
  | some data => rfl
  | none =>
    have miss : i ∉ outside.map Prod.fst := by
      rintro hi
      obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hi
      have ne := List.lookup_eq_none_iff.mp h x hx
      simp at ne
    exact lookup_filter current _ i miss

/-- Successful prefix of the suspension chain. -/
def matched (pay : Pay) : History α → List Nat → History α
  | [], _ => []
  | (xs, outside) :: gs, cs =>
    match pay xs cs with
    | none => []
    | some left => (xs, outside) :: matched pay gs left

/-- Search snapshots from outermost to innermost, then the current view.
Leave duplicate IDs here to state exactly which occurrence wins. -/
def priority (pay : Pay) (gs : History α) (cs : List Nat) : Frames α :=
  (matched pay gs cs).reverse.flatMap Prod.snd

theorem restore_rest (gs : History α) (cs : List Nat) (fs : Frames α) :
    let r := restore suffixPay gs cs fs
    matched suffixPay gs cs ++ r.1 = gs ∧
    (r.1.map Prod.fst, r.2.1) = ReturnedVisibility.Transfer.restore (gs.map Prod.fst) cs := by
  induction gs generalizing cs fs with
  | nil => exact ⟨rfl, rfl⟩
  | cons g gs ih =>
    obtain ⟨xs, outside⟩ := g
    by_cases h : xs.isSuffixOf cs
    · simpa only [restore, matched, suffixPay, h, ↓reduceIte, List.cons_append, List.cons.injEq, true_and,
        List.map_cons, ReturnedVisibility.Transfer.restore] using
        ih (cs.take (cs.length - xs.length)) (overlay outside fs)
    · simp [restore, matched, suffixPay, h, ReturnedVisibility.Transfer.restore]

variable (pay : Pay)

theorem split_history (gs : History α) (cs : List Nat) (fs : Frames α) :
    matched pay gs cs ++ (restore pay gs cs fs).1 = gs := by
  induction gs generalizing cs fs with
  | nil => rfl
  | cons g gs ih =>
    obtain ⟨xs, outside⟩ := g
    cases h : pay xs cs <;> simp [restore, matched, h, ih]

theorem restore_unique (gs : History α) (cs : List Nat) (fs : Frames α)
    (hs : ∀ g ∈ gs, Unique g.2) (hf : Unique fs) : Unique (restore pay gs cs fs).2.2 := by
  induction gs generalizing cs fs with
  | nil => exact hf
  | cons g gs ih =>
    obtain ⟨xs, outside⟩ := g
    rw [restore]
    split
    · exact hf
    · exact ih _ _ (fun g hg => hs g (by simp [hg]))
        (overlay_unique _ _ (hs (xs, outside) (by simp)) hf)

theorem restore_lookup (gs : History α) (cs : List Nat) (fs : Frames α) (i : Nat) :
    (restore pay gs cs fs).2.2.lookup i = (priority pay gs cs ++ fs).lookup i := by
  induction gs generalizing cs fs with
  | nil => rfl
  | cons g gs ih =>
    obtain ⟨xs, outside⟩ := g
    cases h : pay xs cs with
    | none => simp [restore, priority, matched, h]
    | some left =>
      simp only [restore, h]
      rw [ih, List.lookup_append, overlay_lookup]
      simp only [priority, matched, h, List.reverse_cons, List.flatMap_append,
        List.flatMap_cons, List.flatMap_nil, List.append_nil, List.append_assoc, List.lookup_append]

/-- Characterization by a first occurrence in the unfiltered history.
The entire record is recovered from one snapshot, without combining
a permission in one frame with installed scopes from another. -/
theorem first (gs : History α) (cs : List Nat) (fs : Frames α) (i : Nat) (data : α) :
    (restore pay gs cs fs).2.2.lookup i = some data ↔
      ∃ before after, priority pay gs cs ++ fs = before ++ (i, data) :: after ∧
        i ∉ before.map Prod.fst := by
  rw [restore_lookup, List.lookup_eq_some_iff]
  refine exists_congr fun before => exists_congr fun after => and_congr_right fun _ => ?_
  constructor
  · intro h hi
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hi
    simpa using h x hx
  · intro h x hx
    exact bne_iff_ne.mpr (fun eq => h (List.mem_map.mpr ⟨x, hx, eq.symm⟩))

/-- Restoring all matched snapshots can be done before appending the
current frames. This retains the relative order of every new handler. -/
theorem restore_overlay (gs : History α) (cs : List Nat) (fs : Frames α) :
    (restore pay gs cs fs).2.2 = overlay (restore pay gs cs []).2.2 fs := by
  have empty (l : Frames α) : overlay [] l = l := by
    simp only [overlay, List.nil_append]
    exact List.filter_eq_self.mpr (fun _ _ => rfl)
  induction gs generalizing cs fs with
  | nil => exact (empty fs).symm
  | cons g gs ih =>
    obtain ⟨xs, outside⟩ := g
    cases h : pay xs cs with
    | none => simp [restore, h, empty]
    | some left =>
      simp only [restore, h]
      rw [ih, overlay_assoc, ih _ (overlay outside [])]
      simp [show overlay outside [] = outside by simp [overlay]]

theorem restore_ids (gs : History α) (cs : List Nat) (fs : Frames α) (i : Nat) :
    i ∈ (restore pay gs cs fs).2.2.map Prod.fst ↔
      i ∈ (priority pay gs cs).map Prod.fst ∨ i ∈ fs.map Prod.fst := by
  induction gs generalizing cs fs with
  | nil => simp [restore, priority, matched]
  | cons g gs ih =>
    obtain ⟨xs, outside⟩ := g
    cases h : pay xs cs with
    | none => simp [restore, priority, matched, h]
    | some left =>
      simp only [restore, h]
      rw [ih, overlay_ids]
      simp [priority, matched, h, or_assoc]

/-- All new handlers, including their data, are a suffix in unchanged
installation order. Its membership test uses the unfiltered snapshots
independently of the intermediate overlays. -/
theorem new_order (gs : History α) (cs : List Nat) (fs : Frames α) :
    (restore pay gs cs fs).2.2 = (restore pay gs cs []).2.2 ++
      fs.filter (fun p => !((priority pay gs cs).map Prod.fst).contains p.1) := by
  rw [restore_overlay, overlay]
  congr 1
  apply List.filter_congr
  intro p _
  apply Bool.eq_iff_iff.mpr
  simp [restore_ids]

/-- No barrier group can be skipped to restore a deeper snapshot. -/
theorem halt (gs : History α) (cs : List Nat) (fs : Frames α) :
    let r := restore pay gs cs fs
    ∀ g tail, r.1 = g :: tail → pay g.1 r.2.1 = none := by
  induction gs generalizing cs fs with
  | nil => simp [restore]
  | cons g gs ih =>
    obtain ⟨xs, outside⟩ := g
    cases h : pay xs cs with
    | none => simp [restore, h]
    | some left =>
      simp only [restore, h]
      exact ih left (overlay outside fs)

/-- Projection of replay to signed request histories and arbitrary
higher-order transfer states, using the suffix payment rule. -/
theorem signed_suffix {n : Nat} {Key : Type} (coord : Nat → Fin n)
    (grant : Nat → Directed.Permission Key) (gs : History α) (cs : List Nat) (fs : Frames α)
    (st : ReturnedVisibility.Transfer.State) (o : Directed.Occurrence n Key) :
    let r := restore suffixPay gs cs fs
    let ids := gs.map Prod.fst
    let rest := r.1.map Prod.fst
    ReturnedVisibility.Transfer.replay ids cs st =
      ReturnedVisibility.Transfer.replay rest r.2.1 st ∧
    ReturnedVisibility.Transfer.replayRequest coord grant ids cs o =
      ReturnedVisibility.Transfer.replayRequest coord grant rest r.2.1 o := by
  have h := ReturnedVisibility.Transfer.restore_exact coord grant (gs.map Prod.fst) cs st o
  rw [← (restore_rest gs cs fs).2] at h
  exact h

/-- Both lists in this helper are newest first. Erase one matching
credit at a time, leaving the relative order of all other credits intact. -/
private def spend : List Nat → List Nat → Option (List Nat)
  | [], cs => some cs
  | x :: xs, cs => if x ∈ cs then spend xs (cs.erase x) else none

/-- Runtime storage order. Consume each crossing from the right, using
the rightmost matching credit, including on repeated visits to a scope. -/
def multisetPay (xs cs : List Nat) : Option (List Nat) :=
  (spend xs.reverse cs.reverse).map List.reverse

private theorem spend_perm (xs cs rest : List Nat) (h : spend xs cs = some rest) :
    cs.Perm (xs ++ rest) := by
  induction xs generalizing cs with
  | nil =>
    simp only [spend, Option.some.injEq] at h
    subst rest
    exact List.Perm.refl _
  | cons x xs ih =>
    rw [spend] at h
    split at h
    · rename_i hx
      exact (List.perm_cons_erase hx).trans ((ih _ h).cons x)
    · contradiction

private theorem spend_possible (xs cs rest : List Nat) (perm : cs.Perm (xs ++ rest)) :
    ∃ left, spend xs cs = some left := by
  induction xs generalizing cs with
  | nil => exact ⟨cs, rfl⟩
  | cons x xs ih =>
    have hx : x ∈ cs := perm.mem_iff.mpr (by simp)
    rw [spend, ite_eq_left hx]
    apply ih
    simpa using perm.erase x

theorem multisetPay_perm (xs cs rest : List Nat) (h : multisetPay xs cs = some rest) :
    cs.Perm (rest ++ xs) := by
  obtain ⟨left, ok, rfl⟩ := Option.map_eq_some_iff.mp h
  have p := (List.reverse_perm cs).symm.trans (spend_perm _ _ _ ok)
  exact (p.trans ((List.reverse_perm xs).append (List.reverse_perm left).symm)).trans
    List.perm_append_comm

theorem multisetPay_iff (xs cs : List Nat) :
    (∃ rest, multisetPay xs cs = some rest) ↔ ∃ rest, cs.Perm (rest ++ xs) := by
  constructor
  · rintro ⟨rest, h⟩
    exact ⟨rest, multisetPay_perm xs cs rest h⟩
  · rintro ⟨rest, perm⟩
    have p := (List.reverse_perm cs).trans (perm.trans List.perm_append_comm)
    obtain ⟨left, h⟩ := spend_possible xs.reverse cs.reverse rest
      (p.trans ((List.reverse_perm xs).symm.append_right rest))
    exact ⟨left.reverse, by simp [multisetPay, h]⟩

/-- Conservation over the whole matched prefix. The flattened list is in
outermost-first order, the same order as the restored snapshots. -/
theorem multiset_restore (gs : History α) (cs : List Nat) (fs : Frames α) :
    cs.Perm ((restore multisetPay gs cs fs).2.1 ++
      (matched multisetPay gs cs).reverse.flatMap Prod.fst) := by
  induction gs generalizing cs fs with
  | nil => simp [restore, matched]
  | cons g gs ih =>
    obtain ⟨xs, outside⟩ := g
    cases h : multisetPay xs cs with
    | none => simp [restore, matched, h]
    | some left =>
      have p := (multisetPay_perm xs cs left h).trans
        ((ih left (overlay outside fs)).append_right xs)
      simpa [restore, matched, h] using p

end Yulang.RestoredFrames
