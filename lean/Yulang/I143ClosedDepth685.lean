import Yulang.I143DeliverDecision685

namespace Yulang.I143.C685.ClosedDepth
open Common (Ty)
open C681.Rectangles (T)
open Core.PresenceGeneration (TyTerm)

abbrev Code := TyTerm Empty
def denote (t : Code) : Ty := t.eval Common.model Empty.elim
def height : Code → Nat
  | .union a b | .inter a b | .pair a b | .record _ a b | .recordDefault _ a b
    | .arrow a _ b _ => max (height a) (height b) + 1
  | .variant _ p | .required _ p => height p + 1
  | _ => 1

theorem height_pos (t : Code) : 0 < height t := by
  cases t <;> simp [height]

theorem stable (t : Code) (d e : Nat) (hd : height t ≤ d) (he : height t ≤ e) :
    Common.observeTy d (denote t) = Common.observeTy e (denote t) := by
  induction t generalizing d e with
  | var x => exact x.elim
  | base | bottom | top | emptyRecord | exactEmpty => rfl
  | union a b ia ib =>
    simp only [height] at hd he
    change (.union (Common.observeTy d (denote a)) (Common.observeTy d (denote b)) : T) =
      .union (Common.observeTy e (denote a)) (Common.observeTy e (denote b))
    rw [ia d e (by omega) (by omega),ib d e (by omega) (by omega)]
  | inter a b ia ib =>
    simp only [height] at hd he
    change (.inter (Common.observeTy d (denote a)) (Common.observeTy d (denote b)) : T) =
      .inter (Common.observeTy e (denote a)) (Common.observeTy e (denote b))
    rw [ia d e (by omega) (by omega),ib d e (by omega) (by omega)]
  | pair a b ia ib =>
    simp only [height] at hd he
    cases d <;> cases e <;> try omega
    rename_i d e
    change (.pair (Common.observeTy d (denote a)) (Common.observeTy d (denote b)) : T) =
      .pair (Common.observeTy e (denote a)) (Common.observeTy e (denote b))
    rw [ia d e (by omega) (by omega),ib d e (by omega) (by omega)]
  | variant l a ia =>
    simp only [height] at hd he
    cases d <;> cases e <;> try omega
    rename_i d e
    change (.variant l (Common.observeTy d (denote a)) : T) = .variant l (Common.observeTy e (denote a))
    rw [ia d e (by omega) (by omega)]
  | required l a ia =>
    simp only [height] at hd he
    cases d <;> cases e <;> try omega
    rename_i d e
    change (.record l (Common.observeTy d (denote a)) .emptyRecord : T) =
      .record l (Common.observeTy e (denote a)) .emptyRecord
    rw [ia d e (by omega) (by omega)]
  | record l a b ia ib =>
    simp only [height] at hd he
    cases d <;> cases e <;> try omega
    rename_i d e
    change (.record l (Common.observeTy d (denote a)) (Common.observeTy (d+1) (denote b)) : T) =
      .record l (Common.observeTy e (denote a)) (Common.observeTy (e+1) (denote b))
    rw [ia d e (by omega) (by omega),ib (d+1) (e+1) (by omega) (by omega)]
  | recordDefault l a b ia ib =>
    simp only [height] at hd he
    cases d <;> cases e <;> try omega
    rename_i d e
    change (.recordDefault l (Common.observeTy (d+1) (denote a)) (Common.observeTy d (denote b)) : T) =
      .recordDefault l (Common.observeTy (e+1) (denote a)) (Common.observeTy e (denote b))
    rw [ia (d+1) (e+1) (by omega) (by omega),ib d e (by omega) (by omega)]
  | arrow a ri b ro ia ib =>
    simp only [height] at hd he
    cases d <;> cases e <;> try omega
    rename_i d e
    change (.arrow (Common.observeTy d (denote a)) _ (Common.observeTy d (denote b)) _ : T) =
      .arrow (Common.observeTy e (denote a)) _ (Common.observeTy e (denote b)) _
    rw [ia d e (by omega) (by omega),ib d e (by omega) (by omega)]

end Yulang.I143.C685.ClosedDepth
