import Yulang.I143DualMesh684
import Yulang.I143UniversalProfile684

/-! A source always carries an exact semantic certificate, including the
coherence of its two independently selected payload maps. -/
namespace Yulang.I143.C684.DualPiece
open Yulang.I143.C683 UniversalPiece
open Common (Ty)
open CommonEffectRequestGeneration (Computation localEnv)
open Yulang.Core.PresenceGeneration (TyTerm)
open SplitChannels (Tracks)
open RawFlat (lookup)
open C683.OpenMeet (blend)
variable {n : Nat} {α : Type}

structure Layout (n : Nat) (α : Type) where
  keys : Bool → List Nat
  cells : Bool → Nat → Piece n α
  coherent : ∀ (e : α → Computation) (ls : Fin n → Ty),
    DualChannels.Coherent (fun opt l => ((cells opt l).den e).value ls) (keys false) (keys true)

def Layout.env (p : Layout n α) (e : α → Computation) :=
  DualChannels.envelope (p.keys false) (p.keys true) (fun opt l => (p.cells opt l).den e) (p.coherent e)

def Layout.pole (p : Layout n α) (upper : Bool) : TyTerm α :=
  .inter (UniversalProfile.flatTerm false (fun l => (p.cells false l).pol upper) (p.keys false))
    (.union (UniversalProfile.flatTerm true (fun l => (p.cells true l).pol upper) (p.keys true)) .exactEmpty)

theorem Layout.low (p : Layout n α) (e : α → Computation) :
    (p.pole false).eval Common.model e = (p.env e).lower := by
  simp only [Layout.pole,TyTerm.eval,UniversalProfile.flat_interp,Piece.low,Layout.env,
    DualChannels.envelope,DualChannels.concrete]
  rfl

theorem Layout.high (p : Layout n α) (e : α → Computation) :
    (p.pole true).eval Common.model e = (p.env e).upper := by
  simp only [Layout.pole,TyTerm.eval,UniversalProfile.flat_interp,Piece.hi,Layout.env,
    DualChannels.envelope,DualChannels.concrete]
  rfl

structure Source (n : Nat) (α : Type) where
  code : TyTerm (α ⊕ Fin n)
  normal : Layout n α
  view : ∀ e ls, Common.Equivalent (code.eval Common.model (localEnv e ls)) ((normal.env e).value ls)

def Source.asPiece (p : Source n α) : Piece n α where
  term := p.code
  pol := p.normal.pole
  den e := UniversalEnvelope.transport (p.normal.env e)
    (fun ls => p.code.eval Common.model (localEnv e ls)) (p.view e)
  interp _ _ := rfl
  low := p.normal.low
  hi := p.normal.high

def tied (keys : Bool → List Nat) (cells : Nat → Piece n α) : Layout n α where
  keys := keys
  cells _ := cells
  coherent _ _ _ _ _ := Common.subtype_refl _

def fromUniversal (s : UniversalProfile.Source n α) : Source n α where
  code := s.code
  normal := tied (fun opt => if opt then s.normal.constrained else s.normal.mandatory) s.normal.cells
  view := s.view

def fromSplit (s : SplitPiece.Source n α) : Source n α where
  code := s.code
  normal := tied (fun opt => if opt then s.normal.constrained else s.normal.mandatory)
    (fun l => fromTag (s.normal.cells l))
  view e ls := Common.equivalent_trans (s.view e ls)
    (LiftProfiles.split _ _ _ s.normal.sub)

def fromFlat (s : WidthPiece.Source n α) (closed : s.normal.closed = true) : Source n α where
  code := s.code
  normal := tied (fun _ => s.normal.labels)
    (fun l => fromTag (lookup LayeredOpen.topPiece s.normal.rows l))
  view e ls := by
    have v := s.view e ls
    rw [s.normal.value,closed] at v
    have w := WidthRaw.concrete_view true (s.normal.payload e ls)
    rw [s.normal.labels_payload] at w
    apply Common.equivalent_trans v (Common.equivalent_trans w _)
    have keys : lookup .top (s.normal.payload e ls) =
        (fun l => ((lookup LayeredOpen.topPiece s.normal.rows l).den e).value ls) := by
      funext l
      exact RawFlat.lookup_map (fun p : SpinePiece.Piece n α => (p.den e).value ls)
        LayeredOpen.topPiece s.normal.rows l
    rw [keys]
    exact LiftProfiles.flat _ _

def Layout.values (p : Layout n α) (e : α → Computation) (ls : Fin n → Ty) : Bool → Nat → Ty :=
  fun opt l => ((p.cells opt l).den e).value ls

def uses (a b : Layout n α) (join opt : Bool) := DualCombine.active join opt (a.keys opt) (b.keys opt)

def Mesh (a b : Layout n α) (join opt : Bool) :=
  DualMesh.Mesh join (a.keys opt) (b.keys opt) (a.cells opt) (b.cells opt) (uses a b join opt)

def chooseCells (a b : Layout n α) (join : Bool) (parts : ∀ opt, Mesh a b join opt) :
    Bool → Nat → Piece n α := fun opt l => lookup DualMesh.fallback (parts opt).rows l

theorem choose_cells_value (a b : Layout n α) (join : Bool) (parts : ∀ opt, Mesh a b join opt)
    (e : α → Computation) (ls : Fin n → Ty) (opt : Bool) (l : Nat) (hit : l ∈ uses a b join opt) :
    ((chooseCells a b join parts opt l).den e).value ls =
      DualCombine.pack (DualCombine.combineTy join) a.keys b.keys (a.values e ls) (b.values e ls) opt l := by
  have eq := (parts opt).provides l hit
  change (chooseCells a b join parts opt l).term = _ at eq
  rw [← Piece.interp,eq]
  by_cases ha : l ∈ a.keys opt <;> by_cases hb : l ∈ b.keys opt <;> cases join <;>
    simp [DualMesh.cellTerm,DualMesh.termOp,DualCombine.pack,DualCombine.combineTy,
      Layout.values,blend,ha,hb,TyTerm.eval,Piece.interp] <;> rfl

def mergeLayout (a b : Layout n α) (join : Bool) (parts : ∀ opt, Mesh a b join opt) : Layout n α where
  keys := uses a b join
  cells := chooseCells a b join parts
  coherent e ls l hm hc := by
    change l ∈ uses a b join false at hm
    change l ∈ uses a b join true at hc
    change Common.Subtype (((chooseCells a b join parts true l).den e).value ls)
      (((chooseCells a b join parts false l).den e).value ls)
    rw [choose_cells_value a b join parts e ls true l hc,choose_cells_value a b join parts e ls false l hm]
    exact DualCombine.coherent join _ _ _ _ (a.coherent e ls) (b.coherent e ls) l hm hc

private theorem payload_change (m c : List Nat) (p q : Bool → Nat → Ty)
    (equal : ∀ opt l, Tracks m c opt l → p opt l = q opt l) :
    DualChannels.concrete p m c = DualChannels.concrete q m c := by
  unfold DualChannels.concrete
  rw [WidthUnionView.concrete_pointwise false m _ _ (equal false),
    WidthUnionView.concrete_pointwise true c _ _ (equal true)]

theorem combine_view (a b : Layout n α) (join : Bool) (parts : ∀ opt, Mesh a b join opt)
    (e : α → Computation) (ls : Fin n → Ty) :
    Common.Equivalent (DualCombine.combineTy join ((a.env e).value ls) ((b.env e).value ls))
      (((mergeLayout a b join parts).env e).value ls) := by
  let z := mergeLayout a b join parts
  change Common.Equivalent
    (DualCombine.combineTy join (DualChannels.concrete (a.values e ls) (a.keys false) (a.keys true))
      (DualChannels.concrete (b.values e ls) (b.keys false) (b.keys true)))
    (DualChannels.concrete (z.values e ls) (uses a b join false) (uses a b join true))
  have eq := payload_change (uses a b join false) (uses a b join true) (z.values e ls)
    (DualCombine.pack (DualCombine.combineTy join) a.keys b.keys (a.values e ls) (b.values e ls))
    (fun opt l hit => choose_cells_value a b join parts e ls opt l (by cases opt <;> exact hit))
  rw [eq]
  exact DualCombine.concrete_exact join _ _ _ _ (a.coherent e ls) (b.coherent e ls)

private theorem op_equiv (join : Bool) {a a' b b' : Ty}
    (h : Common.Equivalent a a') (k : Common.Equivalent b b') :
    Common.Equivalent (DualCombine.combineTy join a b) (DualCombine.combineTy join a' b') := by
  cases join
  · exact ⟨Common.common_inter_mono h.1 k.1,Common.common_inter_mono h.2 k.2⟩
  · exact ⟨Common.common_union_mono h.1 k.1,Common.common_union_mono h.2 k.2⟩

def merge (join : Bool) (a b : Source n α) :
    Option {z : Source n α // z.code = DualMesh.termOp join a.code b.code} := do
  let m ← DualMesh.mesh join (a.normal.keys false) (b.normal.keys false)
    (a.normal.cells false) (b.normal.cells false) (uses a.normal b.normal join false)
  let c ← DualMesh.mesh join (a.normal.keys true) (b.normal.keys true)
    (a.normal.cells true) (b.normal.cells true) (uses a.normal b.normal join true)
  let cert : ∀ opt, Mesh a.normal b.normal join opt := fun opt => if opt' : opt then opt' ▸ c else
    (by cases opt <;> simp_all : opt = false) ▸ m
  let z : Source n α := {
    code := DualMesh.termOp join a.code b.code
    normal := mergeLayout a.normal b.normal join cert
    view := fun e ls => by
      have first := op_equiv join (a.view e ls) (b.view e ls)
      have second := combine_view a.normal b.normal join cert e ls
      have third := Common.equivalent_trans first second
      cases join <;> exact third
  }
  some ⟨z,rfl⟩

def Layout.push (p : Layout n α) (l : Nat) (f : Piece n α) : Layout n α where
  keys opt := l :: p.keys opt
  cells := DualPush.overwrite l f p.cells
  coherent e ls := by
    have k := DualPush.coherent_push l (p.values e ls) ((f.den e).value ls) (p.keys false) (p.keys true) (p.coherent e ls)
    intro j hm hc
    have exp (opt : Bool) : (((DualPush.overwrite l f p.cells opt j).den e).value ls) =
        DualPush.overwrite l ((f.den e).value ls) (p.values e ls) opt j := by
      by_cases h : j = l <;> simp [DualPush.overwrite,h,Layout.values]
    change Common.Subtype (((DualPush.overwrite l f p.cells true j).den e).value ls)
      (((DualPush.overwrite l f p.cells false j).den e).value ls)
    rw [exp true,exp false]
    exact k j hm hc

theorem Layout.push_view (p : Layout n α) (l : Nat) (f : Piece n α) (e : α → Computation) (ls : Fin n → Ty) :
    Common.Equivalent (Common.record l ((f.den e).value ls) ((p.env e).value ls))
      (((p.push l f).env e).value ls) := by
  change Common.Equivalent
    (Common.record l ((f.den e).value ls) (DualChannels.concrete (p.values e ls) (p.keys false) (p.keys true)))
    (DualChannels.concrete ((p.push l f).values e ls) (l :: p.keys false) (l :: p.keys true))
  have eq : (p.push l f).values e ls = DualPush.overwrite l ((f.den e).value ls) (p.values e ls) := by
    funext opt j
    by_cases h : j = l <;> simp [Layout.values,Layout.push,DualPush.overwrite,h]
  rw [eq]
  exact DualPush.concrete_exact l (p.values e ls) ((f.den e).value ls) _ _ (p.coherent e ls)

end Yulang.I143.C684.DualPiece
