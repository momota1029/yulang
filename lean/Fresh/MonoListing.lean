import Fresh.MonoIndex

namespace Fresh.Mono.Index

variable {α : Type}

/-- Enumerate only populated positions. The two child traversals
    prepend to a shared tail, avoiding repeated list concatenation. -/
def drain : Index α → (Nat → Nat) → List (Nat × α) → List (Nat × α)
  | .empty, _, tail => tail
  | .node x l r, f, tail =>
    let rest := drain l (fun i => f (2*i+1)) (drain r (fun i => f (2*i+2)) tail)
    match x with
    | none => rest
    | some a => (f 0,a) :: rest

def items (t : Index α) (f : Nat → Nat) := t.drain f []

def listing (t : Index α) := t.items id

theorem drain_eq (t : Index α) (f tail) : t.drain f tail = t.items f ++ tail := by
  induction t generalizing f tail with
  | empty => rfl
  | node x l r ih ir =>
    change _ = drain _ _ [] ++ tail
    cases x <;> simp only [drain,ih,ir,List.append_nil,List.cons_append,List.append_assoc]

theorem items_node (x : Option α) (l r : Index α) (f) :
    (node x l r).items f = (x.map (f 0,·)).toList ++
      (l.items fun i => f (2*i+1)) ++ (r.items fun i => f (2*i+2)) := by
  unfold items
  rw [drain.eq_def]
  simp only [drain_eq l,drain_eq r]
  cases x <;> simp [items]

theorem items_mem (t : Index α) (f : Nat → Nat) (k : Nat) (a) :
    (k,a) ∈ t.items f ↔ ∃ i, t.read i = some a ∧ f i = k := by
  induction t generalizing f with
  | empty => simp [items,drain,read]
  | node x l r ih ir =>
    rw [items_node,List.mem_append,List.mem_append,ih,ir]
    simp only [Option.mem_toList,Option.map_eq_some_iff,Prod.mk.injEq]
    constructor
    · rintro ((⟨_,e,eq,rfl⟩ | ⟨i,h,eq⟩) | ⟨i,h,eq⟩)
      · exact ⟨0,e,eq⟩
      · exact ⟨2*i+1,by rw [read,ite_eq_left (by omega),show 2*i/2 = i by omega,h],eq⟩
      · exact ⟨2*i+2,by rw [read,ite_eq_right (by omega),show (2*i+1)/2 = i by omega,h],eq⟩
    · rintro ⟨_|i,h,eq⟩
      · exact .inl (.inl ⟨a,h,eq,rfl⟩)
      · rw [read] at h
        split at h
        · exact .inl (.inr ⟨i/2,h,by rwa [show 2*(i/2)+1 = i+1 by omega]⟩)
        · exact .inr ⟨i/2,h,by rwa [show 2*(i/2)+2 = i+1 by omega]⟩

theorem listing_mem (t : Index α) (k a) : (k,a) ∈ t.listing ↔ t.read k = some a := by
  simp [listing,items_mem]

theorem items_keys (t : Index α) (f : Nat → Nat) {k} (mem : k ∈ (t.items f).map Prod.fst) :
    ∃ i, f i = k := by
  obtain ⟨⟨_,a⟩,h,rfl⟩ := List.mem_map.mp mem
  obtain ⟨i,_,eq⟩ := (t.items_mem ..).mp h
  exact ⟨i,eq⟩

theorem items_unique (t : Index α) (f : Nat → Nat) (inj : ∀ ⦃i j⦄, f i = f j → i = j) :
    ((t.items f).map Prod.fst).Nodup := by
  induction t generalizing f with
  | empty => exact List.nodup_nil
  | node x l r ih ir =>
    rw [items_node,List.append_assoc,List.map_append,List.map_append,List.nodup_append]
    refine ⟨by cases x <;> simp,List.nodup_append.mpr ⟨ih _ ?_,ir _ ?_,?_⟩,?_⟩
    · intro i j h
      have := inj h
      omega
    · intro i j h
      have := inj h
      omega
    · intro i a j b eq
      obtain ⟨k,rfl⟩ := items_keys _ _ a
      obtain ⟨m,rfl⟩ := items_keys _ _ b
      have := inj eq
      omega
    · intro i h j b eq
      cases x <;> simp at h
      rw [h] at eq
      rcases List.mem_append.mp b with c | c <;>
        obtain ⟨k,rfl⟩ := items_keys _ _ c <;> have := inj eq <;> omega

theorem listing_unique (t : Index α) : (t.listing.map Prod.fst).Nodup :=
  t.items_unique id (fun _ _ h => h)

end Fresh.Mono.Index
