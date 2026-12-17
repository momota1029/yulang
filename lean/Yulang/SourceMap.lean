import Std

/-! An origin for a rendered paragraph. Literal bytes keep their offsets.
An embedded value may produce any number of glyph clusters at one use site.
The page, line and cluster identify a placement independently of its text. -/
namespace Yulang.SourceMap

structure Span where
  start : Nat
  stop : Nat
  deriving DecidableEq

def Span.has (s : Span) (i : Nat) := s.start ≤ i ∧ i < s.stop
instance (s : Span) (i : Nat) : Decidable (s.has i) := by unfold Span.has; infer_instance

inductive Origin where
  | literal (base : Nat)
  | site (span : Span)

def project (o : Origin) (cluster : Span) : Span :=
  match o with
  | .literal base => ⟨base + cluster.start, base + cluster.stop⟩
  | .site span => span

/-- Relate a source byte to an emitted byte, independently of pagination. -/
def relates (o : Origin) (src out : Nat) : Prop :=
  match o with
  | .literal base => src = base + out
  | .site span => span.has src

theorem exact (o : Origin) (c : Span) (h : c.start < c.stop) (src : Nat) :
    (project o c).has src ↔ ∃ out, c.has out ∧ relates o src out := by
  cases o with
  | literal base =>
    simp only [project, relates, Span.has]
    constructor
    · intro bound
      exact ⟨src - base, by omega⟩
    · rintro ⟨out, bound, eq⟩
      omega
  | site span =>
    exact ⟨fun hit => ⟨c.start, ⟨Nat.le_refl _, h⟩, hit⟩, fun ⟨_, _, hit⟩ => hit⟩

structure Entry (α : Type) where
  source : Span
  location : α

variable {α : Type}

def forward (m : List (Entry α)) (src : Nat) :=
  (m.filter fun e => e.source.has src).map Entry.location

def backward [DecidableEq α] (m : List (Entry α)) (p : α) :=
  (m.filter fun e => e.location = p).map Entry.source

/-- Return every hit, even for repeated renderings or a split across pages. -/
theorem reciprocal [DecidableEq α] (m : List (Entry α)) (src : Nat) (p : α) :
    p ∈ forward m src ↔ ∃ s ∈ backward m p, s.has src := by
  simp only [forward, backward, List.mem_map, List.mem_filter, decide_eq_true_eq]
  constructor
  · rintro ⟨e, ⟨mem, hit⟩, loc⟩
    exact ⟨e.source, ⟨e, ⟨mem, loc⟩, rfl⟩, hit⟩
  · rintro ⟨_, ⟨e, ⟨mem, loc⟩, rfl⟩, hit⟩
    exact ⟨e, ⟨mem, hit⟩, loc⟩

end Yulang.SourceMap
