import Fresh.WeakRoute

/-! The image contains one job per construction in evaluation order.
    Neither a use nor a chain of aliases adds a job. -/
namespace Fresh.Weak

variable {A T : Type}

def allocs (bs : List (Binding A T)) := bs.filterMap fun b =>
  match b.rhs with
  | .alias _ => none
  | .build a => some a

theorem jobs {bs : List (Binding A T)} {g last n out} (h : Resolves last g n bs out) :
    out.jobs.map Prod.snd = allocs bs ∧
    out.jobs.map Prod.fst = List.range' n out.jobs.length ∧
    out.demands.length ≤ bs.length := by
  induction h with
  | done => simp [allocs]
  | @build _ _ _ _ _ _ t _ ih =>
    obtain ⟨src,seq,cost⟩ := ih
    cases t <;> simp [allocs,ask,src,seq,List.range',Nat.add_comm] at * <;> omega
  | @alias _ _ _ _ _ _ _ t _ _ ih =>
    obtain ⟨src,seq,cost⟩ := ih
    cases t <;> simp [allocs,ask,src,seq] at * <;> omega

def Earlier (g : Names) (n : Nat) := ∀ x i, g x = some i → i < n

theorem Earlier.write {g n i m} (h : Earlier g n) (x : Nat) (le : n ≤ m) (lt : i < m) :
    Earlier (shadow g x i) m := by
  intro y j hit
  unfold shadow at hit
  split at hit
  · cases hit; exact lt
  exact Nat.lt_of_lt_of_le (h _ _ hit) le

def Bundle.Valid (b : Bundle A T) (n : Nat) :=
  b.result < n + b.jobs.length ∧ ∀ p ∈ b.demands, p.1 < n + b.jobs.length

theorem asked {i m : Nat} {ds : List (Nat × T)} (hi : i < m) (t : Option T)
    (h : ∀ p ∈ ds, p.1 < m) : ∀ p ∈ ask i t ds, p.1 < m := by
  cases t with
  | none => exact h
  | some => exact List.forall_mem_cons.mpr ⟨hi,h⟩

theorem valid {bs : List (Binding A T)} {g last n out} (h : Resolves last g n bs out)
    (ok : Earlier g n) : out.Valid n := by
  induction h with
  | done hit => exact ⟨ok _ _ hit,by simp⟩
  | build _ ih =>
    have later := ih (ok.write _ (Nat.le_succ _) (Nat.lt_succ_self _))
    simp only [Bundle.Valid,List.length_cons,Nat.succ_add,Nat.add_succ] at later ⊢
    exact ⟨later.1,asked (by omega) _ later.2⟩
  | alias hit _ ih =>
    have before := ok _ _ hit
    have later := ih (ok.write _ (Nat.le_refl _) before)
    exact ⟨later.1,asked (Nat.lt_of_lt_of_le before (Nat.le_add_right ..)) _ later.2⟩

theorem File.layout {f : File A T} {b} (ok : f.resolve = some b) :
    b.jobs.map Prod.snd = allocs f.body ∧
    b.jobs.map Prod.fst = List.range b.jobs.length ∧
    b.jobs.length ≤ f.body.length ∧ b.demands.length ≤ f.body.length ∧
    b.result < b.jobs.length ∧ ∀ p ∈ b.demands, p.1 < b.jobs.length := by
  have h := (f.resolved _).mp ok
  obtain ⟨src,seq,cost⟩ := jobs h
  have size := congrArg List.length src
  rw [List.length_map] at size
  refine ⟨src,by simpa [List.range_eq_range'] using seq,
    size ▸ List.length_filterMap_le ..,cost,?_⟩
  simpa [Bundle.Valid] using valid h (by simp [Earlier])

end Fresh.Weak
