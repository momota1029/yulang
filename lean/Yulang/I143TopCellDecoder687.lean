import Yulang.I143TopDependentBound687

/-! A positive occurrence in the result may use the same local.
The arrow argument still uses the original local, not its upper cut. -/
namespace Yulang.I143.C687.TopCellDecoder
open Common (Ty Subtype)
open CommonEffectRequestGeneration (Computation localEnv)
open Core.PresenceGeneration (TyTerm RowTerm)
open C683.EndpointBounds (Expr endpoint ordered minimal maximal)
open C684.UniversalEnvelope (Bound attained)
open C684.UniversalPiece (Piece)
open C682.CaptureRestore (row row_exact)
open IndependentResult (write write_self write_away)

variable {n : Nat} {α : Type}
variable {axis : Fin n → Bool}

theorem compare_write (j : Fin n) (a : Ty) (u v : Fin n → Ty)
    (prior : ∀ k, ordered (axis k) (u k) (v k)) :
    ∀ k, ordered (axis k) (write u j a k) (write v j a k) := by
  intro k
  by_cases same : k = j
  · subst k
    rw [write_self,write_self]
    cases axis j <;> exact Common.subtype_refl _
  · rw [write_away u j k same,write_away v j k same]
    exact prior k

def lifted (j : Fin n) (B : Expr axis α true) (e : α → Computation) : Bound (Fin n) :=
  attained (fun ls => B.value e (write ls j .top)) (endpoint axis false) (endpoint axis true)
    (fun ls => ⟨B.monotone e (compare_write j .top _ _ (minimal axis ls)),
      B.monotone e (compare_write j .top _ _ (maximal axis ls))⟩)

theorem top_cut (j : Fin n) (sign : axis j = true) (B : Expr axis α true) (e : α → Computation) :
    (B.cut true).eval Common.model e = (lifted j B e).upper := by
  rw [B.interp]
  change B.value e (endpoint axis true) = B.value e (write (endpoint axis true) j .top)
  congr 1
  funext k
  by_cases same : k = j
  · subst k
    simp [endpoint,write,sign]
  · rw [write_away _ _ _ same]

theorem dominates (j : Fin n) (sign : axis j = true) (B : Expr axis α true) (e : α → Computation)
    (ls : Fin n → Ty) : Subtype (B.value e ls) ((lifted j B e).value ls) := by
  apply B.monotone e
  intro k
  by_cases same : k = j
  · subst k
    rw [write_self,sign]
    exact CommonEffectTypeNormalisation.subtype_top _
  · rw [write_away _ _ _ same]
    cases axis k <;> exact Common.subtype_refl _

def piece (j : Fin n) (sign : axis j = true) (B : Expr axis α true)
    (ri ro : RowTerm α) : Piece n α where
  term := .inter (.var (.inr j)) (.arrow (.var (.inr j)) (ri.rename Sum.inl) B.code (ro.rename Sum.inl))
  pol b := if b then .arrow .bottom ri (B.cut true) ro else .bottom
  den e := TopDependentBound.bound j (B.value e) (lifted j B e) (fun _ => rfl) (dominates j sign B e)
    (ri.eval Common.model e) (ro.eval Common.model e)
  interp e ls := by
    simp only [TyTerm.eval,RowTerm.eval_rename,CommonEffectRequestGeneration.localEnv_comp_inl]
    rfl
  low _ := rfl
  hi e := by simp only [ite_true,TyTerm.eval,top_cut j sign B e]; rfl

def direct (t : TyTerm (α ⊕ Fin n)) : Option {p : Piece n α // p.term = t} :=
  match t with
  | .inter (.var (.inr j)) (.arrow (.var (.inr k)) ri b ro) =>
    let axes := C683.EndpointDecoder.orientation b
    if same : k = j then
      if pos : axes j = true then do
        let B ← C683.EndpointDecoder.parse axes true b
        match inEq : row ri, outEq : row ro with
        | some ri', some ro' =>
          some ⟨piece j pos B.val ri' ro',by
            simp only [piece,same,B.property,row_exact ri ri' inEq,row_exact ro ro' outEq]⟩
        | _,_ => none
      else none
    else none
  | _ => none

def reverseWith
    (check : (t : TyTerm (α ⊕ Fin n)) → Option {p : Piece n α // p.term = t})
    (a b : TyTerm (α ⊕ Fin n)) : Option {p : Piece n α // p.term = .inter a b} := do
  let s ← check (.inter b a)
  let p : Piece n α := {
    term := .inter a b
    pol := s.val.pol
    den e := C684.UniversalEnvelope.transport (s.val.den e)
      (fun ls => (TyTerm.inter a b).eval Common.model (localEnv e ls)) (fun ls => by
        rw [← s.val.interp,s.property]
        let A := a.eval Common.model (localEnv e ls)
        let B := b.eval Common.model (localEnv e ls)
        have le := (Common.common_inter_is_meet A B (.inter A B)).mp (Common.subtype_refl _)
        have ge := (Common.common_inter_is_meet B A (.inter B A)).mp (Common.subtype_refl _)
        exact ⟨(Common.common_inter_is_meet B A _).mpr ⟨le.2,le.1⟩,
          (Common.common_inter_is_meet A B _).mpr ⟨ge.2,ge.1⟩⟩)
    interp _ _ := rfl
    low := s.val.low
    hi := s.val.hi }
  pure ⟨p,rfl⟩

def decode (t : TyTerm (α ⊕ Fin n)) : Option {p : Piece n α // p.term = t} :=
  (MixedCellDecoder.decode t).orElse fun _ => (direct t).orElse fun _ =>
    match t with
    | .inter a b => reverseWith direct a b
    | _ => none

end Yulang.I143.C687.TopCellDecoder
