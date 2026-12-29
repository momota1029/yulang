import Yulang.CompoundAndMap

/-! Accumulators whose alternatives do not all use the same storage.
The table lists recipe ids, not source-level constructor ids. Different
layouts for one constructor can have different recipes. The model starts
with the selected, already captured payload and a valid recipe table.
It leaves allocation, code generation and the VM outside the statement. -/
namespace Yulang.FoldChoice

variable {P : Nat → Type} {tags more : List Nat}

/-- The alternative at a logical position, with its own payload type. -/
abbrev Arm (P : Nat → Type) (tags : List Nat) :=
  (i : Fin tags.length) × P (tags.get i)

/-- Only the selected recipe id and its payload are stored. -/
abbrev Packet (P : Nat → Type) (tags : List Nat) :=
  (k : {t // t ∈ tags}) × P k.val

def capture (a : Arm P tags) : Packet P tags :=
  ⟨⟨tags.get a.1, tags.get_mem a.1⟩, a.2⟩

def lookup (k : {t // t ∈ tags}) : Fin tags.length :=
  ⟨tags.idxOf k.val, List.idxOf_lt_length_iff.mpr k.property⟩

theorem lookup_tag (k : {t // t ∈ tags}) : tags.get (lookup k) = k.val :=
  List.getElem_idxOf (List.idxOf_lt_length_iff.mpr k.property)

def restore (v : Packet P tags) : Arm P tags :=
  ⟨lookup v.1, cast (congrArg P (lookup_tag v.1).symm) v.2⟩

theorem restore_capture (distinct : tags.Nodup) (a : Arm P tags) :
    restore (capture a) = a := by
  apply Sigma.ext
  · apply Fin.ext
    exact distinct.idxOf_getElem a.1.val a.1.isLt
  · exact cast_heq _ a.2

/-- If each alternative is reachable, storing only the recipe number
and payload distinguishes all logical positions exactly when the
recipe numbers are distinct. -/
theorem roundtrip_iff (inhabited : ∀ k ∈ tags, Nonempty (P k)) :
    (∀ a : Arm P tags, restore (capture a) = a) ↔ tags.Nodup := by
  refine ⟨fun h => ?_, restore_capture⟩
  apply List.pairwise_iff_getElem.mpr
  intro i j hi hj lt eq
  have pos (n : Nat) (hn : n < tags.length) : tags.idxOf tags[n] = n := by
    obtain ⟨v⟩ := inhabited _ (List.getElem_mem hn)
    exact congrArg (fun a => a.1.val) (h ⟨⟨n, hn⟩, v⟩)
  have same := pos i hi
  rw [eq, pos j hj] at same
  exact (Nat.ne_of_lt lt) same.symm

theorem capture_restore (p : Packet P tags) : capture (restore p) = p := by
  apply Sigma.ext
  · exact Subtype.ext (lookup_tag p.1)
  · exact cast_heq _ p.2

/-- Adding alternatives can move the logical positions of old recipes. -/
def widen (included : tags ⊆ more) (p : Packet P tags) : Packet P more :=
  ⟨⟨p.1.val, included p.1.property⟩, p.2⟩

def observe (a : Arm P tags) : (k : Nat) × P k :=
  ⟨tags.get a.1, a.2⟩

theorem restore_widen (included : tags ⊆ more) (a : Arm P tags) :
    observe (restore (widen included (capture a))) = observe a := by
  have eq := capture_restore (widen included (capture a))
  exact congrArg (fun p : Packet P more => (⟨p.1.val, p.2⟩ : (k : Nat) × P k)) eq

structure Codec (α : Type) where
  Slot : Type
  save : α → Slot
  read : Slot → α
  roundtrip : ∀ a, read (save a) = a

def tagged (P : Nat → Type) (distinct : tags.Nodup) : Codec (Arm P tags) :=
  ⟨Packet P tags, capture, restore, restore_capture distinct⟩

variable {α β γ : Type}

def direct (α : Type) : Codec α := ⟨α, id, id, fun _ => rfl⟩

def Codec.product (a : Codec α) (b : Codec β) : Codec (α × β) where
  Slot := a.Slot × b.Slot
  save v := (a.save v.1, b.save v.2)
  read v := (a.read v.1, b.read v.2)
  roundtrip v := by simp only [a.roundtrip, b.roundtrip]

def Codec.optional (a : Codec α) : Codec (Option α) where
  Slot := Option a.Slot
  save := Option.map a.save
  read := Option.map a.read
  roundtrip v := by cases v <;> simp [a.roundtrip]

variable {m : Type → Type} [Monad m] [LawfulMonad m]

/-- Transfer to slots after any finite prefix, including no prefix. -/
theorem fold_prefix (c : Codec α) (step : α → β → m α) (xs : List β) (z : α) (n : Nat) :
    (do
      let a ← (xs.take n).foldlM step z
      (xs.drop n).foldlM (fun r x => do pure (c.save (← step (c.read r) x))) (c.save a)) =
      (do pure (c.save (← xs.foldlM step z))) :=
  CompoundAndMap.fold_prefix_snapshot _ _ c.roundtrip step xs z n

/-- Write the entire captured value to a single private location. -/
def put (rs : Nat → γ) (dst : Nat) (v : γ) : Nat → γ :=
  fun i => if i = dst then v else rs i

theorem put_twice (rs : Nat → γ) (dst : Nat) (x y : γ) :
    put (put rs dst x) dst y = put rs dst y := by
  funext i
  by_cases h : i = dst <;> simp [put, h]

/-- The callback sees the previous value. It may change its alternative
on every step. The only register replaced is the destination. -/
theorem fold_store (c : Codec α) (step : α → β → m α) (xs : List β)
    (rs : Nat → c.Slot) (dst : Nat) (z : α) :
    xs.foldlM (fun r x => do pure (put r dst (c.save (← step (c.read (r dst)) x))))
        (put rs dst (c.save z)) =
      (do pure (put rs dst (c.save (← xs.foldlM step z)))) := by
  induction xs generalizing z with
  | nil => simp
  | cons x xs ih =>
    simp only [List.foldlM, bind_assoc, pure_bind, put_twice]
    have here : put rs dst (c.save z) dst = c.save z := by simp [put]
    simp only [here, c.roundtrip, ih]

/-- A seed taken from a different register survives a fold, including
when the input is empty. The result is observed by reading the new slot. -/
theorem fold_private (c : Codec α) (step : α → β → m α) (xs : List β)
    (rs : Nat → c.Slot) (src dst : Nat) (fresh : src ≠ dst) :
    (do
      let r ← xs.foldlM
        (fun r x => do pure (put r dst (c.save (← step (c.read (r dst)) x))))
        (put rs dst (c.save (c.read (rs src))))
      pure (r src, c.read (r dst))) =
      (do pure (rs src, ← xs.foldlM step (c.read (rs src)))) := by
  rw [fold_store]
  simp [put, fresh, c.roundtrip]

/-- For recipes the initial snapshot can be an ordinary register copy.
Neither reading the original packet nor re-encoding it is necessary. -/
theorem tagged_private (distinct : tags.Nodup)
    (step : Arm P tags → β → m (Arm P tags)) (xs : List β)
    (rs : Nat → Packet P tags) (src dst : Nat) (fresh : src ≠ dst) :
    (do
      let r ← xs.foldlM
        (fun r x => do pure (put r dst (capture (← step (restore (r dst)) x))))
        (put rs dst (rs src))
      pure (r src, restore (r dst))) =
      (do pure (rs src, ← xs.foldlM step (restore (rs src)))) := by
  simpa only [tagged, capture_restore] using
    fold_private (tagged P distinct) step xs rs src dst fresh

end Yulang.FoldChoice
