import Yulang.I144LexicalAgreementC691

/-! The operation-free part of a resolved family source has the same
typing in an empty operation table. This includes arbitrary lexical
lambda and let structure; it is not a whitelist of examples. -/
namespace Yulang.I144.C691.Lexical
open Yulang.I141.C675 (Resolved)
open Yulang.I142.C677 (Input Declarative)
open CommonEffectRecursiveSource (SemanticSignature)
open CommonEffectRequestGeneration (Computation)
open C690.Fragment (Program F test)
open C690.Interface (Typed)
open Yulang.I143.C689

def quiet : Resolved s → Bool
  | .var _ | .lit _ | .emptyRecord => true
  | .lam a | .fst a | .snd a | .field _ a | .variant _ a | .boundary _ a => quiet a
  | .app a b | .letE a b | .pair a b | .record _ a b => quiet a && quiet b
  | .branch a b c => quiet a && quiet b && quiet c
  | .request .. | .handler .. => false

theorem quiet_agrees (S T : List SemanticSignature) (e : Resolved s)
    (h : quiet e = true) : Agree S T e.embed := by
  induction e with
  | var | lit | emptyRecord => trivial
  | request | handler => contradiction
  | lam e ih | fst e ih | snd e ih | field _ e ih | variant _ e ih | boundary _ e ih =>
    exact ih h
  | app a b ia ib | letE a b ia ib | pair a b ia ib | record _ a b ia ib =>
    obtain ⟨l,r⟩ := Bool.and_eq_true_iff.mp h
    exact ⟨ia l,ib r⟩
  | branch a b c ia ib ic =>
    obtain ⟨ab,r⟩ := Bool.and_eq_true_iff.mp h
    obtain ⟨l,m⟩ := Bool.and_eq_true_iff.mp ab
    exact ⟨ia l,ib m,ic r⟩

theorem quiet_same_count (e : Resolved s) (h : quiet e = true) (u v : Nat)
    (ctx : List C690.Fragment.Binder) (callee : Bool) :
    C690.Fragment.expr u ctx callee e = C690.Fragment.expr v ctx callee e := by
  induction e generalizing ctx callee with
  | var | lit | emptyRecord | boundary => rfl
  | request | handler => contradiction
  | lam a ih | fst a ih | snd a ih | field _ a ih | variant _ a ih =>
    simp only [C690.Fragment.expr,ih h]
  | app a b ia ib | letE a b ia ib | pair a b ia ib | record _ a b ia ib =>
    obtain ⟨l,r⟩ := Bool.and_eq_true_iff.mp h
    simp only [C690.Fragment.expr,ia l,ib r]
  | branch a b c ia ib ic =>
    obtain ⟨ab,r⟩ := Bool.and_eq_true_iff.mp h
    obtain ⟨l,m⟩ := Bool.and_eq_true_iff.mp ab
    simp only [C690.Fragment.expr,ia l,ib m,ic r]

def emptyTable (i : SymbolicEntry.Input n) : Input 1 := ⟨[],[],i.ast⟩

theorem same_typed (i : SymbolicEntry.Input n) (h : quiet i.ast = true)
    (v : Fin n → Common.Ty) (out : Computation) :
    Typed (Program.family (s := s) i) v out ↔ Declarative (emptyTable i) out := by
  constructor
  · intro t
    exact retype t (quiet_agrees _ [] i.ast h) (.nil)
  · intro t
    exact retype t (quiet_agrees [] _ i.ast h) (.nil)

theorem still_in_F (i : SymbolicEntry.Input n) (h : quiet i.ast = true)
    (inside : F (Program.family (s := s) i)) :
    F (Program.ground (n := n) (emptyTable i)) := by
  change C690.Fragment.family i = true at inside
  have source := (Bool.and_eq_true_iff.mp inside).1
  change C690.Fragment.ground (emptyTable i) = true
  have same := quiet_same_count i.ast h 0 i.table.length [] false
  simpa only [C690.Fragment.ground,emptyTable,List.all_nil,Bool.true_and,List.map_nil,List.length_nil,same] using source

theorem empty_admissible (i : SymbolicEntry.Input n) : (emptyTable i).Admissible := ⟨rfl,List.nodup_nil⟩

end Yulang.I144.C691.Lexical
