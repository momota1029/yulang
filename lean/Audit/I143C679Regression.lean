import Yulang.I143CombinedResume679
import Yulang.I143MixedPairShape678

namespace Yulang.I143.C679.Regression
open Yulang.I142.C677 (Input infer)
open Yulang.I141.C675 (Resolved)
open CommonEffectRequestGeneration (Declaration)
open Combined (resume)

private def echo : Declaration Empty := ⟨1,31,[],.var (.inr 0),.var (.inr 0)⟩
private def echoInput (arm : Resolved 1) : Input 1 := ⟨[echo],[],.handler .all 0
  (.request 0 (.lit .bool)) (.var 0) arm⟩
private def flip : Declaration Empty := ⟨0,19,[],.base .unit,.base .bool⟩
private def other : Declaration Empty := ⟨0,23,[],.base .unit,.base .bool⟩
private def stripBody (a : Resolved 1) : Resolved 1 := .handler (.only [19]) 0 a (.var 0) (.lit .bool)
private def strip (body : Resolved 1) : Input 1 :=
  ⟨[flip],[⟨.base .bool,[19]⟩,⟨.base .bool,[]⟩],stripBody body⟩
private def glue : Resolved 1 :=
  .lam (.pair (.app (.var 1) (.lit .unit)) (.app (.var 0) (.lit .unit)))
private def prepare (op : Nat) : Resolved 1 :=
  .lam (.app (.var 1) (.lam (.request op (.lit .unit))))
private def both : Input 1 := ⟨[flip,other],[],.lam (.letE glue (.pair (prepare 0) (prepare 1)))⟩
private def one : Input 1 := ⟨[flip],[],.lam (.lit .int)⟩

#guard (resume (echoInput (.app (.var 1) (.var 0)))).alternatives.length == 1
#guard match resume (echoInput (.app (.lit .int) (.var 0))) with
  | .rejected => true
  | _ => false
#guard (resume Yulang.I143.C678.MixedShape.input).alternatives.length == 1
#guard (resume (echoInput (.pair (.var 1) (.var 0)))).alternatives.length == 1
#guard !(resume (strip (.var 0))).alternatives.isEmpty
#guard !(resume (strip (.branch (.var 1) (.var 0) (.var 0)))).alternatives.isEmpty
#guard (infer both).alternatives.length == 2
#guard (resume both).alternatives.length == 2
#guard !(resume one).alternatives.isEmpty

end Yulang.I143.C679.Regression
