import Yulang.I143SplitOpenParser686

/-! Preserve the distinction between open-unknown and optional-known.
The latter is rewritten only with a verified fallback comparison. -/
namespace Yulang.I143.C686.SplitOptional
open Common (Ty rowLe Subtype)
open CommonFinite (ProbeAt MaskedProbeAt ProbeStep MaskedProbeStep producerLeAt_iff_probe)
open C681.Rectangles (T)
open C682.CovariantChannels (E O)
open C683.WidthTable (profile)
open SplitOpenMeet (surface concrete field_read optional_read observe_succ)
open SplitOpenCompare (Dominates)
open SplitOpenEnvelope (from_subtype)

private theorem selected (p q : Nat → T) (m c : List Nat) (k r : Nat) (e : E) (h : List Nat)
    (sub : ∀ l ∈ m, l ∈ c) (dom : Dominates r m p q) (free : k ∉ h) (f : T) (o : O)
    (notM : k ∉ m) (cell : T)
    (when : (k ∉ c ∧ cell = .top) ∨
      (k ∈ c ∧ cell = q k ∧ (ProbeAt rowLe r e (q k) o → ProbeAt rowLe r e f o))) :
    (MaskedProbeAt rowLe r e h (surface p q m c) (.optional k o) ∧
      (MaskedProbeAt rowLe r e h (surface p q m c) (.field k .trivial) ∨
        ProbeAt rowLe r e f o)) ↔ ProbeAt rowLe r e cell o := by
  rw [optional_read _ _ _ _ sub _ _ _ _ _ (fun h => dom k h e o),field_read]
  simp only [notM,false_and,false_or]
  have trivialAllowed : ∀ X : T, o = .trivial → ProbeAt rowLe r e X o :=
    fun X h => h ▸ CommonFinite.probeAt_trivial _ _
  rcases when with ⟨absent,rfl⟩ | ⟨hit,rfl,below⟩
  · have top : ProbeAt rowLe r e (.top : T) o ↔ o = .trivial := by
      cases r <;> cases o <;> simp [ProbeAt,ProbeStep,MaskedProbeStep]
    rw [top]
    simp [profile,absent,free]
    exact trivialAllowed f
  · simp [profile,hit,free]
    exact ⟨fun h => h.1.elim id (trivialAllowed _),fun h => ⟨Or.inl h,below h⟩⟩

theorem mask_exact (p q : Nat → T) (m c : List Nat) (k r : Nat) (e : E) (h : List Nat)
    (sub : ∀ l ∈ m, l ∈ c) (dom : Dominates r m p q) (f cell : T) (o : O)
    (notM : k ∉ m)
    (when : (k ∉ c ∧ cell = .top) ∨ (k ∈ c ∧ cell = q k ∧
      ∀ t, ProbeAt rowLe r e (q k) t → ProbeAt rowLe r e f t)) :
    MaskedProbeAt rowLe r e h (.recordDefault k (surface p q m c) f) o ↔
      MaskedProbeAt rowLe r e h (.record k cell (surface p q m c)) o := by
  have sel (o : O) (free : k ∉ h) := selected p q m c k r e h sub dom free f o notM cell
    (when.elim Or.inl (fun ⟨hit,eq,how⟩ => Or.inr ⟨hit,eq,how o⟩))
  cases o <;> try (cases r <;> rfl)
  case field j o =>
    by_cases eq : j = k ∧ k ∉ h
    · obtain ⟨rfl,free⟩ := eq
      have t := sel o free
      cases r <;> simpa [MaskedProbeAt,ProbeAt,ProbeStep,MaskedProbeStep,free] using t
    · cases r <;> simp [MaskedProbeAt,MaskedProbeStep,eq]
  case optional j o =>
    by_cases eq : j = k ∧ k ∉ h
    · obtain ⟨rfl,free⟩ := eq
      have t := sel o free
      have disj : (ProbeAt rowLe r e cell o ∨ o = .trivial) ↔ ProbeAt rowLe r e cell o :=
        ⟨fun h => h.elim id (fun z => z ▸ CommonFinite.probeAt_trivial _ _),Or.inl⟩
      have both := (or_congr t Iff.rfl).trans disj
      cases r <;> simpa [MaskedProbeAt,ProbeAt,ProbeStep,MaskedProbeStep,free] using both
    · cases r <;> simp [MaskedProbeAt,MaskedProbeStep,eq]

theorem concrete_exact (p q : Nat → Ty) (m c : List Nat) (k : Nat) (f cell : Ty)
    (sub : ∀ l ∈ m, l ∈ c) (dom : ∀ l ∈ m, Subtype (q l) (p l)) (notM : k ∉ m)
    (when : (k ∉ c ∧ cell = .top) ∨ (k ∈ c ∧ cell = q k ∧ Subtype f (q k))) :
    Common.Equivalent (Common.recordDefault k (concrete p q m c) f)
      (Common.record k cell (concrete p q m c)) := by
  have read (d r : Nat) (e : E) (o : O) :
      ProbeAt rowLe r e (Common.observeTy d (Common.recordDefault k (concrete p q m c) f)) o ↔
        ProbeAt rowLe r e (Common.observeTy d (Common.record k cell (concrete p q m c))) o := by
    cases d with
    | zero => rfl
    | succ d =>
      change ProbeAt rowLe r e (.recordDefault k (Common.observeTy (d+1) (concrete p q m c))
        (Common.observeTy d f)) o ↔
        ProbeAt rowLe r e (.record k (Common.observeTy d cell) (Common.observeTy (d+1) (concrete p q m c))) o
      rw [observe_succ]
      have k := mask_exact _ _ m c k r e [] sub (from_subtype d r m p q dom)
        (Common.observeTy d f) (Common.observeTy d cell) o notM
        (when.elim
          (fun ⟨no,eq⟩ => Or.inl ⟨no,by rw [eq]; cases d <;> rfl⟩)
          (fun ⟨hit,eq,isBelow⟩ => Or.inr ⟨hit,congrArg (Common.observeTy d) eq,
            (producerLeAt_iff_probe _ _ _).mp (isBelow d r) e⟩))
      cases r <;> exact k
  exact ⟨fun d r => (producerLeAt_iff_probe _ _ _).mpr (fun e o h => (read d r e o).mpr h),
    fun d r => (producerLeAt_iff_probe _ _ _).mpr (fun e o h => (read d r e o).mp h)⟩

end Yulang.I143.C686.SplitOptional
