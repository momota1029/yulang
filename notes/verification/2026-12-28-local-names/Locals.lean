/-! Lexical names only. Local entries shadow peers. Insertions replace
the previous value in place, or append a fresh binding. Promotion copies
the rows to a map. Ordered traversal of the table is not assumed. -/
namespace LocalNames
variable {N V : Type} [DecidableEq N]

abbrev Table (N V : Type) := N → Option V

def write (f : Table N V) (k : N) (v : Option V) : Table N V :=
  fun n => if n = k then v else f n

def read (n : N) : List (N × V) → Option V
  | [] => none
  | (k,v) :: rest => if n = k then some v else read n rest

def put (k : N) (v : V) : List (N × V) → List (N × V)
  | [] => [(k,v)]
  | (name,old) :: rest =>
      if k = name then (name,v) :: rest else (name,old) :: put k v rest

def remove (k : N) : List (N × V) → List (N × V)
  | [] => []
  | p :: rest => if k = p.1 then rest else p :: remove k rest

def table (xs : List (N × V)) : Table N V := fun n => read n xs

theorem put_exact (xs : List (N × V)) (k : N) (v : V) :
    table (put k v xs) = write (table xs) k (some v) := by
  funext n
  simp only [table, write]
  induction xs with
  | nil => simp [put, read]
  | cons p rest ih =>
      obtain ⟨name, old⟩ := p
      by_cases h : k = name
      · subst name
        by_cases e : n = k <;> simp [put, read, e]
      · by_cases e : n = name
        · subst n
          simp [put, read, h, Ne.symm h]
        · simp [put, read, h, e, ih]

theorem absent (xs : List (N × V)) (k : N) (h : k ∉ xs.map Prod.fst) :
    read k xs = none := by
  induction xs with
  | nil => rfl
  | cons p rest ih =>
      obtain ⟨n,v⟩ := p
      simp only [List.map_cons, List.mem_cons, not_or] at h
      simp [read, h.1, ih h.2]

theorem remove_exact (xs : List (N × V)) (unique : (xs.map Prod.fst).Nodup) (k : N) :
    table (remove k xs) = write (table xs) k none := by
  funext n
  simp only [table, write]
  induction xs with
  | nil => simp [remove, read]
  | cons p rest ih =>
      obtain ⟨name, old⟩ := p
      simp only [List.map_cons, List.nodup_cons] at unique
      by_cases h : k = name
      · subst name
        by_cases e : n = k
        · subst n
          simp [remove, absent rest k unique.1]
        · simp [remove, read, e]
      · by_cases e : n = name
        · subst n
          simp [remove, read, h, Ne.symm h]
        · simp [remove, read, h, e, ih unique.2]

def publish (f : Table N V) (xs : List (N × V)) : Table N V :=
  xs.foldl (fun acc p => write acc p.1 (some p.2)) f

theorem publish_exact (xs : List (N × V)) (unique : (xs.map Prod.fst).Nodup)
    (f : Table N V) (n : N) :
    publish f xs n = (read n xs).or (f n) := by
  induction xs generalizing f with
  | nil => rfl
  | cons p rest ih =>
      obtain ⟨k,v⟩ := p
      simp only [List.map_cons, List.nodup_cons] at unique
      change publish (write f k (some v)) rest n = _
      rw [ih unique.2]
      by_cases h : n = k
      · subst n
        simp [read, write, absent rest k unique.1]
      · simp [read, write, h]

theorem promote (xs : List (N × V)) (unique : (xs.map Prod.fst).Nodup) :
    publish (fun _ => none) xs = table xs := by
  funext n
  rw [publish_exact xs unique]
  simp [table]

def visible (locals peers : Table N V) (n : N) := (locals n).or (peers n)

theorem restore (locals outer peers : Table N V) (k n : N) :
    visible (write locals k (outer k)) peers n =
      if n = k then visible outer peers n else visible locals peers n := by
  by_cases h : n = k <;> simp [visible, write, h]

#print axioms put_exact
#print axioms remove_exact
#print axioms publish_exact
#print axioms promote
#print axioms restore

theorem mem_put (xs : List (N × V)) (k n : N) (v : V) :
    n ∈ (put k v xs).map Prod.fst ↔ n = k ∨ n ∈ xs.map Prod.fst := by
  induction xs with
  | nil => simp [put]
  | cons p rest ih =>
      obtain ⟨name,old⟩ := p
      by_cases h : k = name
      · subst name
        simp [put]
      · simp [put, h, ih, or_left_comm]

theorem put_unique (xs : List (N × V)) (unique : (xs.map Prod.fst).Nodup) (k : N) (v : V) :
    ((put k v xs).map Prod.fst).Nodup := by
  induction xs with
  | nil => simp [put]
  | cons p rest ih =>
      obtain ⟨name,old⟩ := p
      simp only [List.map_cons, List.nodup_cons] at unique
      by_cases h : k = name
      · simp [put, h, unique]
      · simp [put, h, ih unique.2, mem_put, Ne.symm h, unique.1]

theorem remove_sublist (xs : List (N × V)) (k : N) :
    (remove k xs).Sublist xs := by
  induction xs with
  | nil => exact .slnil
  | cons p rest ih =>
      by_cases h : k = p.1
      · simp [remove, h]
      · simpa [remove, h] using ih.cons_cons p

theorem remove_unique (xs : List (N × V)) (unique : (xs.map Prod.fst).Nodup) (k : N) :
    ((remove k xs).map Prod.fst).Nodup :=
  unique.sublist ((remove_sublist xs k).map Prod.fst)

#print axioms put_unique
#print axioms remove_unique

end LocalNames
