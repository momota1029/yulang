import Yulang.I146SharedCallbackSaturationC701

/-! The existing constructor pass creates precisely one scoped result
site per leaf. No new branch is needed inside visit/compile. -/
namespace Yulang.I146.C701.Callback

open Core.PresenceGeneration (CompTerm)
open Yulang.I143.C688
open Yulang.I145.C697
open Yulang.I146.C698.Shared
open Yulang.I146.C698.Shared.Assembly (Port Node Build Call Value rootInput compile bindCall)
open Yulang.I146.C698.Shared.IR (RowIR)

variable {n key : Nat} {table : List (SymbolicCenter.Ref n)}

def rowPort (p : Port n) : RowIR (Port n) := .atom (.param p)

def Trace.node (j : Nat) : Trace table key → Node n
  | .leaf _ _ _ _ _ _ b =>
    ⟨.union (.var (.param (.site j))) (.base b),
      .join (.minus [key] (.join (rowPort .argument) (rowPort (.site j)))) (.join .empty .empty)⟩
  | .pair a b => (a.node j).append .pair (b.node (j+a.count))

def callAt (i : Nat) : Call n := ⟨.pure (.base .unit),i⟩

def Trace.onBuild (p : Trace table key) (st : Build n) : Build n :=
  ⟨st.next+p.count,st.calls ++ (List.range' st.next p.count).map callAt,
    List.replicate p.count key ++ st.permits⟩

theorem append_allocations (p q : Trace table key) (st : Build n) :
    q.onBuild (p.onBuild st) = (p.pair q).onBuild st := by
  have sites : List.range' st.next p.count ++ List.range' (st.next+p.count) q.count =
      List.range' st.next (p.count+q.count) := by
    simpa only [Nat.one_mul] using
      (List.range'_append (s := st.next) (step := 1) (m := p.count) (n := q.count))
  have permit : List.replicate q.count key ++ List.replicate p.count key =
      List.replicate (p.count+q.count) key := by
    rw [List.replicate_append_replicate,Nat.add_comm q.count p.count]
  unfold Trace.onBuild
  simp only [Trace.count,Nat.add_assoc,List.append_assoc,← List.map_append,sites]
  rw [← List.append_assoc (List.replicate q.count key) (List.replicate p.count key),permit]

theorem actual_compile_trace (p : Trace table key) (st : Build n) (env : List (Option (Node n))) :
    compile table (some rootInput::env) p.ast st = some (p.node st.next,p.onBuild st) := by
  induction p generalizing st env with
  | leaf op ref found identity perm allowed b =>
    cases identity
    simp [Trace.ast,Trace.node,Trace.count,compile,bindCall,rootInput,rowPort,
      Yulang.I146.C698.Shared.Assembly.Node.pure,Node.append,CompTerm.pure,Trace.onBuild,callAt,found,allowed,
      Yulang.I146.C698.Shared.IR.render,Yulang.I146.C698.Shared.IR.renderPieces,
      Yulang.I146.C698.Shared.IR.flatten, Yulang.I145.C696.Readback.codeSlots,
      Yulang.I145.C696.Readback.typeSlots,Yulang.I145.C696.Readback.rowSlots,bind,Option.pure_def]
  | pair l r il ir =>
    simp only [Trace.ast,compile,bind]
    rw [il st env]
    simp only [Option.bind_some]
    rw [ir (l.onBuild st) env]
    simp only [Option.bind_some,Option.pure_def,Trace.node,append_allocations]
    rfl

theorem ordinary_visit_defers_callback_trace (p : Trace table key) (site : Nat)
    (env : List (Emitter.Saved n)) :
    Emitter.visit table (.mono (.var (Emitter.localName site))::env) p.ast (site+1) = none := by
  induction p with
  | leaf op ref found identity perm allowed b => rfl
  | pair l r il ir =>
    simp only [Trace.ast,Emitter.visit,bind,il,Option.bind_none]

theorem actual_dispatch_is_port_branch (p : Trace table key) :
    Yulang.I146.C698.Shared.Assembly.selectedDraft table p.input.ast =
      Yulang.I146.C698.Shared.Assembly.portDraft table p.input.ast := by
  have missing : Emitter.visit table [] p.input.ast 0 = none := by
    change Emitter.visit table [] (.lam p.ast) 0 = none
    simp only [Emitter.visit,ordinary_visit_defers_callback_trace,bind,Option.bind_none]
  simp [Yulang.I146.C698.Shared.Assembly.selectedDraft,
    Yulang.I146.C698.Shared.Assembly.ordinaryDraft,Emitter.FiniteAdapter.run,missing,bind,Option.orElse]

end Yulang.I146.C701.Callback
