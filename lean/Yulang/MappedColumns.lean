import Yulang.MappedChoice
import Yulang.FoldColumns

/-!
§3c.1, §4b.1. A mapper may return a product with a choice in one
position and ordinary, possibly nested, columns in another. Keep the
two buffers aligned even when a companion row has no children. The
ordinary layout is instantiated separately at each application.
-/
namespace Yulang.MappedColumns

open FoldColumns FoldChoice

variable {α β X : Type} {P : Nat → Type} {dst : List Nat}

abbrev Buffers (α β : Type) (t : Layout) := List α × t.Columns β

def store (t : Layout) (xs : List (α × t.Row β)) : Buffers α β t :=
  (xs.map Prod.fst, pack t (xs.map Prod.snd))

def read (t : Layout) (s : Buffers α β t) : List (α × t.Row β) :=
  s.1.zip (unpack t s.2)

def push (t : Layout) (s : Buffers α β t) (v : α × t.Row β) : Buffers α β t :=
  (s.1 ++ [v.1], join t s.2 (pack t [v.2]))

theorem read_store (t : Layout) (xs : List (α × t.Row β)) :
    read t (store t xs) = xs := by
  simp only [read, store, unpack_pack]
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [ih]

theorem push_store (t : Layout) (xs : List (α × t.Row β)) (v : α × t.Row β) :
    push t (store t xs) v = store t (xs ++ [v]) := by
  simp [store, push, pack_append]

/-- A zip alone could discard the end of either buffer. Check that
every packet has a row and there are no hidden or malformed columns. -/
def Aligned (t : Layout) (s : Buffers α β t) : Prop :=
  s.1.length = (unpack t s.2).length ∧ pack t (unpack t s.2) = s.2

theorem aligned_store (t : Layout) (xs : List (α × t.Row β)) : Aligned t (store t xs) := by
  simp [Aligned, store, unpack_pack]

theorem aligned_iff (t : Layout) (s : Buffers α β t) :
    Aligned t s ↔ store t (read t s) = s := by
  constructor
  · rintro ⟨size, shape⟩
    simp only [read, store, List.map_fst_zip (Nat.le_of_eq size),
      List.map_snd_zip (Nat.le_of_eq size.symm), shape]
  · intro eq
    rw [← eq]
    exact aligned_store _ _

abbrev Seen (P : Nat → Type) (β : Type) (t : Layout) := ((k : Nat) × P k) × t.Row β

def view (t : Layout) (v : Packet P dst × t.Row β) : Seen P β t :=
  (observe (restore v.1), v.2)

def recover (t : Layout) (s : Buffers (Packet P dst) β t) : List (Seen P β t) :=
  (read t s).map (view t)

theorem view_packet (t : Layout) (v : Packet P dst × t.Row β) :
    view t v = (⟨v.1.1.val, v.1.2⟩, v.2) :=
  congrArg (fun p : Packet P dst => ((⟨p.1.val, p.2⟩ : (k : Nat) × P k), v.2))
    (capture_restore v.1)

theorem recover_injective (t : Layout) {s z : Buffers (Packet P dst) β t}
    (hs : Aligned t s) (hz : Aligned t z) (eq : recover t s = recover t z) : s = z := by
  have inj : Function.Injective (view (P := P) (dst := dst) (β := β) t) := by
    rintro ⟨⟨⟨k, hk⟩, a⟩, row⟩ ⟨⟨⟨l, hl⟩, b⟩, col⟩
    rw [view_packet, view_packet]
    intro h
    obtain ⟨keys, rfl⟩ := Prod.mk.inj h
    obtain ⟨rfl, he⟩ := Sigma.mk.inj keys
    cases he
    rfl
  have same : read t s = read t z :=
    (List.map_inj_right (f := view t) (fun _ _ h => inj h)).mp eq
  rw [← (aligned_iff t _).mp hs, ← (aligned_iff t _).mp hz, same]

/-- No inhabitedness assumption is needed for a concrete trace.
Only the packets actually present have to fit. -/
theorem represents_iff (t : Layout) (xs : List (Seen P β t)) :
    (∃ s : Buffers (Packet P dst) β t, Aligned t s ∧ recover t s = xs) ↔
      ∀ v ∈ xs, v.1.1 ∈ dst := by
  constructor
  · rintro ⟨s, _, rfl⟩ v hv
    obtain ⟨w, _, rfl⟩ := List.mem_map.mp hv
    rw [view_packet]
    exact w.1.1.property
  · intro ok
    let rows : List (Packet P dst × t.Row β) := xs.attach.map fun v =>
      (⟨⟨v.val.1.1, ok _ v.property⟩, v.val.1.2⟩, v.val.2)
    refine ⟨store t rows, aligned_store _ _, ?_⟩
    simp [recover, read_store, rows, Function.comp_def, view_packet]
    exact List.attach_map_subtype_val xs

def emit (t : Layout) {tags : List Nat} (covered : tags ⊆ dst)
    (v : Arm P tags × t.Row β) : Packet P dst × t.Row β :=
  (widen covered (capture v.1), v.2)

theorem view_emit (t : Layout) {tags : List Nat} (covered : tags ⊆ dst)
    (v : Arm P tags × t.Row β) :
    view t (emit t covered v) = (observe v.1, v.2) := by
  simp [view, emit, restore_widen]

variable {m : Type → Type} [Monad m] [LawfulMonad m] {routes : X → List Nat}

/-- One call per visit. A step can inspect all earlier results and
perform effects before choosing its reply. -/
def step (t : Layout) (covered : ∀ x, routes x ⊆ dst)
    (f : ∀ x, List (Seen P β t) → m (Arm P (routes x) × t.Row β))
    (s : Buffers (Packet P dst) β t) (x : X) : m (Buffers (Packet P dst) β t) := do
  let v ← f x (recover t s)
  pure (push t s (emit t (covered x) v))

/-- Keep the full buffer invariant, including the columns which a
shorter zip would hide. Every prefix may serve as the next initial state. -/
theorem stored_fold (t : Layout) (covered : ∀ x, routes x ⊆ dst)
    (f : ∀ x, List (Seen P β t) → m (Arm P (routes x) × t.Row β))
    (xs : List X) (init : List (Packet P dst × t.Row β)) :
    xs.foldlM (step t covered f) (store t init) =
      store t <$> xs.foldlM (fun acc x => do
        let v ← f x (acc.map (view t))
        pure (acc ++ [emit t (covered x) v])) init := by
  apply fold_encoded
  intro s x
  simp [step, recover, read_store, push_store]

theorem observe_fold (t : Layout) (covered : ∀ x, routes x ⊆ dst)
    (f : ∀ x, List (Seen P β t) → m (Arm P (routes x) × t.Row β))
    (xs : List X) (init : List (Packet P dst × t.Row β)) :
    (recover t <$> xs.foldlM (step t covered f) (store t init)) =
      xs.foldlM (fun acc x => do
        let v ← f x acc
        pure (acc ++ [(observe v.1, v.2)])) (init.map (view t)) := by
  induction xs generalizing init with
  | nil => simp [recover, read_store]
  | cons x xs ih =>
    have eq : recover t (store t init) = init.map (view t) := by simp [recover, read_store]
    simp only [List.foldlM_cons, step, eq, bind_assoc, pure_bind, push_store, map_bind]
    simp [ih, view_emit]

theorem observe_map (t : Layout) (covered : ∀ x, routes x ⊆ dst)
    (f : ∀ x, m (Arm P (routes x) × t.Row β)) (xs : List X) :
    (recover t <$> xs.foldlM (step t covered (fun x _ => f x)) ([], blank t)) =
      xs.mapM (fun x => (fun v => (observe v.1, v.2)) <$> f x) := by
  have eq := observe_fold t covered (fun x _ => f x) xs []
  have trace := CompoundAndMap.map_trace
    (fun x => (fun v => (observe v.1, v.2)) <$> f x) xs []
  simp only [store, List.map_nil, pack_nil] at eq
  rw [eq]
  simpa using trace

end Yulang.MappedColumns
