import Yulang.I143PackedRowFixture686

namespace Yulang.I143.C686.SchemeKeyBoundary
open Common (Occurrence Row rowLe)
open RowKeyCut (keep)
open CommonSignedChoiceSolver (Problem instantiateRows)
open RowSchemeImage (active)
open CommonSignedFlowFamily (Action)

theorem action_key (a : Action) (p q : Occurrence) (run : a.run p = some q) :
    p.1 = q.1 := by
  cases a with
  | identity =>
    obtain rfl := Option.some.inj run
    rfl
  | shift i h delta =>
    obtain rfl := Option.some.inj run
    rfl
  | residual keys =>
    simp only [Action.run] at run
    split at run
    · contradiction
    · obtain rfl := Option.some.inj run
      rfl

def keys (p : Problem n) : List Nat := p.heads.map (fun seed => seed.2.1)

theorem model_keep (p : Problem n) (R : Fin n → Row) (S : Nat → Prop)
    (allow : ∀ k ∈ keys p, S k) (h : p.Models R) : p.Models (keep S ∘ R) := by
  refine ⟨?_,?_⟩
  · intro c m source target good run
    obtain ⟨slot, listed, yes⟩ := h.1 c m source target good.1 run
    exact ⟨slot,listed,yes,(action_key c.action source target run) ▸ good.2⟩
  · intro seed m
    exact ⟨h.2 seed m,allow _ (List.mem_map.mpr ⟨seed,m,rfl⟩)⟩

theorem model_image (p : Problem n) (q : Fin n → Row) :
    ∃ a, ∀ slot x, instantiateRows p a slot x ↔
      instantiateRows p q slot x ∧ x.1 ∈ keys (active p) := by
  let S : Nat → Prop := fun k => k ∈ keys (active p)
  let R := instantiateRows p q
  have picture : (active p).Models R := (RowSchemeImage.image_exact _ _).mp ⟨q,rfl⟩
  have seen := model_keep (active p) R S (fun _ h => h) picture
  obtain ⟨a,same⟩ := (RowSchemeImage.image_exact _ _).mpr seen
  exact ⟨a,fun slot x => by rw [same]; rfl⟩

open CommonSignedUnionCompilation (Scheme)

theorem scheme_image (p : Scheme n) (q : Fin p.slots → Row) :
    ∃ a, ∀ slot x, p.instantiate a slot x ↔
      p.instantiate q slot x ∧ x.1 ∈ keys (active p.rows) := by
  obtain ⟨a,h⟩ := model_image p.rows q
  exact ⟨a,fun slot x => h (p.input slot) x⟩

structure UnaryScheme where
  inputs : Nat
  scheme : Scheme inputs
  slot : Fin inputs

def UnaryScheme.holds (u : UnaryScheme) (R : Row) : Prop :=
  ∃ a, u.scheme.instantiate a u.slot = R

theorem full_not_exact {ι : Type} (schemes : ι → UnaryScheme) :
    ¬ ∀ R, rowLe C685.ArrowShape.rowAll R ↔ ∃ i, (schemes i).holds R := by
  intro exact
  obtain ⟨i,a,_⟩ := (exact _).mp (Common.rowLe_refl C685.ArrowShape.rowAll)
  let c := schemes i
  obtain ⟨b,h⟩ := scheme_image c.scheme a
  have full := (exact _).mpr ⟨i,b,rfl⟩
  let k := C681.AdaptiveTags.next (keys (active c.scheme.rows))
  have fresh := C681.AdaptiveTags.next_fresh (keys (active c.scheme.rows))
  exact fresh ((h c.slot (k,[])).mp (full (k,[]) trivial)).2

theorem authored_guard_not_exact {ι : Type} (key : Nat) (schemes : ι → UnaryScheme) :
    ¬ ∀ R, Yulang.I142.C677.Declarative
      (Yulang.I143.C682.Actual.input key C685.HandlerExact.authored)
      (C685.HandlerFiniteRows.outer key R,Common.rowEmpty) ↔ ∃ i, (schemes i).holds R := by
  intro h
  exact full_not_exact schemes (fun R => (RowBoundaryActual.exact_parameter_family key R).symm.trans (h R))

end Yulang.I143.C686.SchemeKeyBoundary
