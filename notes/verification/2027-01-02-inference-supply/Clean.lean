import Std

/-!
Both graphs use the same universe of birth tokens. Reusing a storage slot
for another vertex requires a fresh token. An absent vertex can be an
isolated token without a label. Edges point from supplier to consumer.
The relation forgets parallel edge counts and adjacency order.
-/
namespace Yuami.Supply

structure Graph (V L : Type) where
  edge : V → V → Prop
  label : V → Option L

variable {V L : Type} {old current : Graph V L} {clean : V → Prop}

/-- Closure under old predecessors suffices because incoming edges agree. -/
structure Stable (old current : Graph V L) (clean : V → Prop) : Prop where
  incoming : ∀ {i j}, clean j → (old.edge i j ↔ current.edge i j)
  closed : ∀ {i j}, clean j → old.edge i j → clean i
  local_eq : ∀ {i}, clean i → old.label i = current.label i

theorem Stable.symm (h : Stable old current clean) : Stable current old clean where
  incoming hj := (h.incoming hj).symm
  closed hj e := h.closed hj ((h.incoming hj).mpr e)
  local_eq hi := (h.local_eq hi).symm

/-- The list records every hop's destination, last hop first. -/
inductive Path (g : Graph V L) (s : V) : List V → V → Prop where
  | here : Path g s [] s
  | step {xs i j} : Path g s xs i → g.edge i j → Path g s (j :: xs) j

def Reach (g : Graph V L) (s t : V) : Prop := ∃ xs, Path g s xs t

def SameSCC (g : Graph V L) (s t : V) : Prop := Reach g s t ∧ Reach g t s

def Source (g : Graph V L) (s : V) (a : L) (t : V) : Prop :=
  g.label s = some a ∧ Reach g s t

variable {s t : V} {xs : List V} {a : L}

theorem Stable.transport (h : Stable old current clean)
    (p : Path old s xs t) (ht : clean t) : clean s ∧ Path current s xs t := by
  induction p with
  | here => exact ⟨ht, .here⟩
  | step _ e ih =>
    obtain ⟨hs, q⟩ := ih (h.closed ht e)
    exact ⟨hs, .step q ((h.incoming ht).mp e)⟩

theorem Stable.path_iff (h : Stable old current clean) (ht : clean t) :
    Path old s xs t ↔ Path current s xs t :=
  ⟨fun p => (h.transport p ht).2, fun p => (h.symm.transport p ht).2⟩

theorem Stable.reach_iff (h : Stable old current clean) (ht : clean t) :
    Reach old s t ↔ Reach current s t :=
  exists_congr fun _ => h.path_iff ht

/-- The other endpoint is unrestricted. A path back to t forces it clean. -/
theorem Stable.scc_iff (h : Stable old current clean) (ht : clean t) :
    SameSCC old s t ↔ SameSCC current s t := by
  constructor
  · rintro ⟨⟨ys, p⟩, back⟩
    obtain ⟨hs, q⟩ := h.transport p ht
    exact ⟨⟨ys, q⟩, (h.reach_iff hs).mp back⟩
  · rintro ⟨⟨ys, p⟩, back⟩
    obtain ⟨hs, q⟩ := h.symm.transport p ht
    exact ⟨⟨ys, q⟩, (h.reach_iff hs).mpr back⟩

theorem Stable.source_iff (h : Stable old current clean) (ht : clean t) :
    Source old s a t ↔ Source current s a t := by
  constructor
  · rintro ⟨label, ys, p⟩
    obtain ⟨hs, q⟩ := h.transport p ht
    exact ⟨(h.local_eq hs).symm.trans label, ys, q⟩
  · rintro ⟨label, ys, p⟩
    obtain ⟨hs, q⟩ := h.symm.transport p ht
    exact ⟨(h.local_eq hs).trans label, ys, q⟩

/-- Reuse old source facts only at clean vertices. Elsewhere start from
current labels and extend only along current edges into dirty vertices.
The inductive definition requires finite evidence even inside a cycle. -/
inductive Splice (old current : Graph V L) (clean : V → Prop) (s : V) (a : L) :
    V → Prop where
  | reuse {i} : clean i → Source old s a i → Splice old current clean s a i
  | seed : ¬ clean s → current.label s = some a → Splice old current clean s a s
  | step {i j} : Splice old current clean s a i → current.edge i j → ¬ clean j →
      Splice old current clean s a j

theorem Stable.splice_iff [DecidablePred clean] (h : Stable old current clean) :
    Splice old current clean s a t ↔ Source current s a t := by
  constructor
  · intro fact
    induction fact with
    | reuse hi cached => exact (h.source_iff hi).mp cached
    | seed _ label => exact ⟨label, [], .here⟩
    | step _ e _ ih =>
      obtain ⟨label, ys, p⟩ := ih
      exact ⟨label, _, .step p e⟩
  · rintro ⟨label, ys, p⟩
    induction p with
    | here =>
      by_cases hs : clean s
      · exact .reuse hs ((h.source_iff hs).mpr ⟨label, [], .here⟩)
      · exact .seed hs label
    | @step zs i j q e ih =>
      by_cases hj : clean j
      · exact .reuse hj ((h.source_iff hj).mpr ⟨label, _, .step q e⟩)
      · exact .step ih e hj

#print axioms Stable.path_iff
#print axioms Stable.reach_iff
#print axioms Stable.scc_iff
#print axioms Stable.source_iff
#print axioms Stable.splice_iff
end Yuami.Supply
