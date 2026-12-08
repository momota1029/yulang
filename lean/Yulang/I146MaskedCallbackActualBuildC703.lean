import Yulang.I146MaskedCallbackIndependentC703
import Yulang.I146PerPortMaskSoundnessC703
import Yulang.I146SharedCallbackCloseC701

/-! For every finite callback trace, the existing compiler allocates
the same call sites and declared permission list, whether or not
different leaves remove different keys. The new closer consumes
this actual ledger; nothing is registered per test program. -/
namespace Yulang.I146.C703.Masks.Callback

open Core.PresenceGeneration (CompTerm)
open Yulang.I143.C688
open Yulang.I146.C698.Shared (Name)
open Yulang.I146.C698.Shared.Assembly
open Yulang.I146.C698.Shared.IR (RowIR flatten)
open Yulang.I146.C701.Callback (callAt wire wire_uses_only_root_and_sites port_equal_from_membership)
open Yulang.I145.C696.Readback (typeSlots)

variable {n : Nat} {table : List (SymbolicCenter.Ref n)}

def rowPort (p : Port n) : RowIR (Port n) := .atom (.param p)

def Trace.node (j : Nat) : Trace table → Node n
  | .leaf _ ref _ _ _ b =>
    ⟨.union (.var (.param (.site j))) (.base b),
      .join (.minus [ref.declaration] (.join (rowPort .argument) (rowPort (.site j)))) (.join .empty .empty)⟩
  | .pair a b => (a.node j).append .pair (b.node (j+a.count))

def Trace.keysReverse : Trace table → List Nat
  | .leaf _ ref _ _ _ _ => [ref.declaration]
  | .pair a b => b.keysReverse++a.keysReverse

def Trace.onBuild (p : Trace table) (st : Build n) : Build n :=
  ⟨st.next+p.count,st.calls ++ (List.range' st.next p.count).map callAt,
    p.keysReverse ++ st.permits⟩

theorem the_ordinary_build_composes_its_own_allocations (p q : Trace table) (st : Build n) :
    q.onBuild (p.onBuild st) = (p.pair q).onBuild st := by
  have sites : List.range' st.next p.count ++ List.range' (st.next+p.count) q.count =
      List.range' st.next (p.count+q.count) := by
    simpa only [Nat.one_mul] using
      (List.range'_append (s := st.next) (step := 1) (m := p.count) (n := q.count))
  simp only [Trace.onBuild,Trace.count,Trace.keysReverse,Nat.add_assoc,List.append_assoc,← List.map_append,sites]

theorem actual_compile_uses_declared_identities_independently
    (p : Trace table) (st : Build n) (env : List (Option (Node n))) :
    compile table (some rootInput::env) p.ast st = some (p.node st.next,p.onBuild st) := by
  induction p generalizing st env with
  | leaf op ref found perm allowed b =>
    simp [Trace.ast,Trace.node,Trace.count,compile,bindCall,rootInput,rowPort,
      Node.pure,Node.append,CompTerm.pure,Trace.onBuild,Trace.keysReverse,callAt,found,allowed,
      Yulang.I146.C698.Shared.IR.render,Yulang.I146.C698.Shared.IR.renderPieces,
      flatten,Yulang.I145.C696.Readback.codeSlots,Yulang.I145.C696.Readback.rowSlots,
      typeSlots,bind,Option.pure_def]
  | pair l r il ir =>
    simp only [Trace.ast,compile,bind]
    rw [il st env]
    simp only [Option.bind_some]
    rw [ir (l.onBuild st) env]
    simp only [Option.bind_some,Option.pure_def,Trace.node,the_ordinary_build_composes_its_own_allocations]
    rfl

def Trace.entries (j : Nat) : Trace table → List (Entry (Port n))
  | .leaf _ ref _ _ _ _ => [(.argument,[ref.declaration]),(.site j,[ref.declaration])]
  | .pair a b => a.entries j ++ b.entries (j+a.count)

theorem the_actual_ir_flattens_with_its_per_leaf_masks (p : Trace table) (j : Nat) :
    flatten (p.node j).effects = pieces (p.entries j) := by
  induction p generalizing j with
  | leaf _ _ _ _ _ _ => rfl
  | pair l r L R =>
    change flatten (l.node j).effects ++ flatten (r.node (j+l.count)).effects = _
    simp only [L,R,Trace.entries,pieces,List.map_append]

theorem only_the_allocated_argument_and_result_ports_occur (p : Trace table) (j : Nat) :
    (p.entries j).map Prod.fst = wire (List.range' j p.count) := by
  induction p generalizing j with
  | leaf _ _ _ _ _ _ => rfl
  | pair l r L R =>
    rw [Trace.entries,List.map_append,L,R]
    have range : List.range' j l.count ++ List.range' (j+l.count) r.count =
        List.range' j (l.count+r.count) := by
      simpa only [Nat.one_mul] using (List.range'_append (s := j) (step := 1) (m := l.count) (n := r.count))
    unfold wire
    rw [← List.flatMap_append,range]
    rfl

theorem the_traced_result_does_not_read_the_unbound_argument_or_tail (p : Trace table) (j : Nat) :
    (typeSlots (p.node j).value).all allowedInResult = true := by
  induction p generalizing j with
  | leaf _ _ _ _ _ _ => rfl
  | pair a b A B =>
    change (typeSlots (a.node j).value ++ typeSlots (b.node (j+a.count)).value).all allowedInResult = true
    rw [List.all_append,A,B]
    rfl

theorem used_ports_are_exactly_the_root_and_allocated_sites
    (p : Trace table) (j : Nat) (key : Port n) :
    key ∈ (p.entries j).map Prod.fst ↔ key = .argument ∨ ∃ i, j ≤ i ∧ i < j+p.count ∧ key = .site i := by
  rw [only_the_allocated_argument_and_result_ports_occur]
  have split : ∃ a rest, List.range' j p.count = a::rest := by
    have pos := count_positive p
    refine ⟨j,List.range' (j+1) (p.count-1),?_⟩
    calc
      _ = List.range' j ((p.count-1)+1) := congrArg (List.range' j ·) (by omega)
      _ = _ := List.range'_succ
  obtain ⟨a,rs,w⟩ := split
  have step := wire_uses_only_root_and_sites a rs key
  rw [← w] at step
  refine step.trans ?_
  simp only [List.mem_cons,List.mem_map,List.mem_range'_1]
  constructor
  · rintro (h | ⟨i,⟨lo,hi⟩,rfl⟩)
    · exact .inl h
    · exact .inr ⟨i,lo,hi,rfl⟩
  · rintro (h | ⟨i,lo,hi,rfl⟩)
    · exact .inl h
    · exact .inr ⟨i,⟨lo,hi⟩,rfl⟩

def outputCode (p : Trace table) : CompTerm (Name (Port n)) :=
  permittedCode (p.entries 0) (callAt 0) ((List.range' 1 (p.count-1)).map callAt) (p.node 0).value

def emittedDraft (p : Trace table) : Draft n := ⟨p.keysReverse,outputCode p⟩

theorem actual_masked_draft_reads_every_trace (p : Trace table) :
    Masks.draft table p.input.ast = some (emittedDraft p) := by
  change (do
    let (nd,st) ← compile table [some rootInput] p.ast (base : Build n)
    let code ← Masks.close nd st
    return (⟨st.permits,code⟩ : Draft n)) = _
  rw [actual_compile_uses_declared_identities_independently p base []]
  simp only [bind,Option.bind_some]
  let st : Build n := p.onBuild base
  change (Masks.close (p.node 0) st).bind (fun code => some (Draft.mk st.permits code)) = _
  have known : collect (flatten (p.node 0).effects) = some (p.entries 0) := by
    rw [the_actual_ir_flattens_with_its_per_leaf_masks,collecting_any_finite_formal_piece_list_recovers_its_masks]
  have h := count_positive p
  have range : List.range' 0 p.count = 0 :: List.range' 1 (p.count-1) := calc
    _ = List.range' 0 ((p.count-1)+1) := congrArg (List.range' 0 ·) (by omega)
    _ = _ := List.range'_succ
  have publicPorts : samePorts ((p.entries 0).map Prod.fst) (ports st) = true := by
    rw [only_the_allocated_argument_and_result_ports_occur]
    apply port_equal_from_membership
    intro q
    have got := wire_uses_only_root_and_sites (n := n) 0 (List.range' 1 (p.count-1)) q
    rw [← range] at got
    simpa only [st,Trace.onBuild,base,ports,List.nil_append,List.map_map,Function.comp_def,callAt] using got
  have realCalls : st.calls = callAt 0 :: (List.range' 1 (p.count-1)).map callAt := by
    change ([] ++ (List.range' 0 p.count).map callAt) = _
    rw [range]
    rfl
  rw [actual_masked_draft_chooses_only_computed_ports _ _ _ _ _ known publicPorts
    (the_traced_result_does_not_read_the_unbound_argument_or_tail p 0) realCalls]
  change some (⟨p.keysReverse ++ [],outputCode p⟩ : Draft n) = _
  rw [List.append_nil]
  rfl

end Yulang.I146.C703.Masks.Callback
