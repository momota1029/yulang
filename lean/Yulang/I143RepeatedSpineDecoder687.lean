import Yulang.I143SpineEnvelope687

namespace Yulang.I143.C687.RepeatedSpineDecoder
open Common (Ty Subtype)
open CommonEffectRequestGeneration (Computation localEnv localEnv_comp_inl)
open Core.PresenceGeneration (TyTerm RowTerm)
open C683.EndpointBounds (Expr endpoint)
open C684.UniversalPiece (Piece)
open C682.CaptureRestore (row row_exact)
open C679.DenseClauses (tyNames)
open IndependentResult (write)
open MixedCellDecoder (apart stable)

variable {n : Nat} {α : Type}
variable {axis : Fin n → Bool}

abbrev Frame (α : Type) := RowTerm α × RowTerm α

def render (A B : TyTerm α) : List (Frame α) → TyTerm α
  | [] => B
  | (i,o)::fs => .arrow A i (render A B fs) o

def remap (f : α → β) (fs : List (Frame α)) : List (Frame β) :=
  fs.map (fun p => (p.1.rename f,p.2.rename f))

def rows (e : α → Computation) (fs : List (Frame α)) : List RepeatedSpine.Frame :=
  fs.map fun p => (p.1.eval Common.model e,p.2.eval Common.model e)

theorem render_eval (A B : TyTerm α) (F : List (Frame α)) (e : α → Computation) :
    (render A B F).eval Common.model e =
      RepeatedSpine.chain (A.eval Common.model e) (B.eval Common.model e) (rows e F) := by
  induction F with
  | nil => rfl
  | cons p ps ih =>
    cases p
    simp only [render,TyTerm.eval,ih,rows,List.map_cons,RepeatedSpine.chain]
    rfl

theorem rows_remap (F : List (Frame α)) (e : α → Computation) (ls : Fin n → Ty) :
    rows (localEnv e ls) (remap Sum.inl F) = rows e F := by
  unfold rows remap
  simp only [List.map_map,RowTerm.eval_rename,Function.comp_def]
  rfl

structure Repeated (j : Fin n) (t : TyTerm (α ⊕ Fin n)) where
  frames : List (Frame α)
  terminal : TyTerm (α ⊕ Fin n)
  code : render (.var (.inr j)) terminal (remap Sum.inl frames) = t

def extract (j : Fin n) : (t : TyTerm (α ⊕ Fin n)) → Repeated j t
  | .arrow (.var (.inr k)) i b o =>
    if same : k = j then
      match hI : row i, hO : row o with
      | some ii,some oo =>
        let more := extract j b
        ⟨(ii,oo) :: more.frames,more.terminal,by
          simp only [render,remap,List.map_cons,same,row_exact i ii hI,row_exact o oo hO]
          exact congrArg (fun t => TyTerm.arrow (.var (.inr j)) i t o) more.code⟩
      | _,_ => ⟨[],.arrow (.var (.inr k)) i b o,rfl⟩
    else ⟨[],.arrow (.var (.inr k)) i b o,rfl⟩
  | t => ⟨[],t,rfl⟩
termination_by structural t => t

abbrev Far (j : Fin n) (B : Expr axis α true) : Prop :=
  axis j = true ∨ (tyNames B.code).all (apart j) = true

theorem cut_eq (j : Fin n) (B : Expr axis α true) (valid : Far j B) (e : α → Computation) :
    (B.cut true).eval Common.model e = (TopCellDecoder.lifted j B e).upper := by
  rcases valid with yes | unused
  · exact TopCellDecoder.top_cut j yes B e
  · rw [B.interp]
    exact (stable j B.code unused e (endpoint axis true) .top).symm

theorem below (j : Fin n) (B : Expr axis α true) (valid : Far j B) (e : α → Computation)
    (ls : Fin n → Ty) : Subtype (B.value e ls) ((TopCellDecoder.lifted j B e).value ls) := by
  rcases valid with yes | unused
  · exact TopCellDecoder.dominates j yes B e ls
  · have same : ((TopCellDecoder.lifted j B e).value ls) = B.value e ls := stable j B.code unused e ls .top
    rw [same]
    exact Common.subtype_refl _

def piece (j : Fin n) (B : Expr axis α true) (valid : Far j B)
    (F : List (Frame α)) : Piece n α where
  term := .inter (.var (.inr j)) (render (.var (.inr j)) B.code (remap Sum.inl F))
  pol bit := if bit then render .bottom (B.cut true) F else .bottom
  den e := SpineEnvelope.bound j (rows e F) (B.value e) (TopCellDecoder.lifted j B e)
    (fun _ => rfl) (below j B valid e)
  interp e ls := by
    simp only [TyTerm.eval,render_eval,rows_remap]
    rfl
  low _ := rfl
  hi e := by simp only [ite_true,render_eval,TyTerm.eval,cut_eq j B valid e]; rfl

def direct (t : TyTerm (α ⊕ Fin n)) : Option {p : Piece n α // p.term = t} :=
  match t with
  | .inter (.var (.inr j)) right => do
    let read := extract j right
    if read.frames.isEmpty then none else do
      let B ← C683.EndpointDecoder.parse (C683.EndpointDecoder.orientation read.terminal) true read.terminal
      if yes : Far j B.val then
        some ⟨piece j B.val yes read.frames,by
          simp only [piece,B.property,read.code]⟩
      else none
  | _ => none

def decode (t : TyTerm (α ⊕ Fin n)) : Option {p : Piece n α // p.term = t} :=
  (TopCellDecoder.decode t).orElse fun _ => (direct t).orElse fun _ =>
    match t with
    | .inter a b => TopCellDecoder.reverseWith direct a b
    | _ => none

end Yulang.I143.C687.RepeatedSpineDecoder

namespace Yulang.I143.C687.SpineResume
def entry : C683.Pipeline.Entry := CertifiedCellResume.entry TopCellResume.entry RepeatedSpineDecoder.decode
abbrev run {s : Nat} := @C683.Pipeline.Entry.base entry s
abbrev check {s : Nat} := @CertifiedCellResume.check TopCellResume.entry RepeatedSpineDecoder.decode s
abbrev readback {s : Nat} := @CertifiedCellResume.readback TopCellResume.entry RepeatedSpineDecoder.decode s
end Yulang.I143.C687.SpineResume
