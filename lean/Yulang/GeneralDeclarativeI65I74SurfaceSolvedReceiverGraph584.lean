import Yulang.GeneralDeclarativeI65I74SurfaceSolvedWhereExact584

/-! Source wrapper observation for the next root stage. This keeps
the original nominal list node as a distinct physical endpoint. Merely
having a child on a structural cycle does not put the wrapper on it. -/
namespace Yulang.GeneralDeclarativeI65.I72.SurfaceA1Goal570.S1.S2.RecursivePrincipal582
namespace SolvedReceiver584

open CommonRoleRegularGraph
open CommonRoleGraphBisimulation (regularAt)
open S3.NominalWhere579 (argument)

def embed (n : Fin 3) : Fin 4 := ⟨n.val,by have h := n.isLt; omega⟩
def receiverNode : Fin 4 := 3

def liftChild : Node 3 → Node 4
  | .unresolved => .unresolved
  | .scalar key => .scalar key
  | .structural field cs => .structural field (cs.map embed)
  | .nominal name cs => .nominal name (cs.map embed)

def wrap (s : Scheme) (ctor : Nat) : Graph 4 := fun i =>
  if h : i.val < 3 then liftChild (SolvedView583.graphOf s ⟨i.val,h⟩)
  else .nominal ctor [embed itemNode]

def readWrapper (p : TypedPrefix) (a : ValueComponent) (s : Scheme) : Option (Graph 4) := do
  let slot ← argument p.call.receiverSlot p.call.listCtor p.equations
  if slot = a.itemSlot ∧ p.call.listCtor = listKey then some (wrap s p.call.listCtor) else none

theorem wrapper_comes_from_first_actual_receiver_equation
    {f : File} {q : Nat} {c : Call} {t : Tape} {p : TypedPrefix} {r : RecTyping}
    (raw : WrittenPayload f q c t p r) :
    readWrapper p (componentOfPrefix p r) (fromKnownCache (componentOfPrefix p r)) =
      some (wrap (fromKnownCache (componentOfPrefix p r)) listKey) := by
  have row := (S3.NominalWhere579.Complete580.first_receiver_of_actual_prefix
    raw.tape raw.executablePrefix).2
  unfold readWrapper
  rw [row]
  simp [componentOfPrefix,raw.prefixExact.exactOccurrence.itemSlot,
    raw.prefixExact.exactOccurrence.listCtor]

theorem actual_wrapper_has_its_literal_nominal_position (s : Scheme) (ctor : Nat) :
    wrap s ctor receiverNode = .nominal ctor [embed itemNode] := rfl

theorem payload_in_wrapper_preserves_exact_written_field
    (a : ValueComponent) (ctor : Nat) (n : Fin 3) :
    wrap (fromKnownCache a) ctor (embed n) = .structural a.nextLabel [embed retNode] := by
  simp [embed,wrap,liftChild,n.isLt,SolvedView583.all_actual_solved_nodes_read_the_same_written_field]

theorem wrapper_is_not_on_a_nonempty_path_to_itself
    (a : ValueComponent) (ctor : Nat) :
    ¬ ∃ n ∈ successors (wrap (fromKnownCache a) ctor) receiverNode,
      FiniteWorklist.Path (successors (wrap (fromKnownCache a) ctor)) n receiverNode := by
  let g := wrap (fromKnownCache a) ctor
  have same : successors g receiverNode = [embed itemNode] := rfl
  have stay : ∀ {n m : Fin 4}, FiniteWorklist.Path (successors g) n m → n.val < 3 → m.val < 3 := by
    intro n m path
    induction path with
    | nil _ => exact id
    | @cons first middle last step rest ih =>
      intro h
      have e : first = embed ⟨first.val,h⟩ := Fin.ext rfl
      rw [e] at step
      have v : successors g (embed ⟨first.val,h⟩) = [embed retNode] := by
        simp [g,successors,payload_in_wrapper_preserves_exact_written_field]
      rw [v] at step
      have hm : middle = embed retNode := List.mem_singleton.mp step
      exact ih (by rw [hm]; decide)
  rintro ⟨n,mem,route⟩
  rw [same] at mem
  have e : n = embed itemNode := List.mem_singleton.mp mem
  have impossible := stay route (by rw [e]; decide)
  exact (show ¬ receiverNode.val < 3 by decide) impossible

theorem physical_receiver_is_not_any_payload_endpoint
    {f : File} {q : Nat} {c : Call} {t : Tape} {p : TypedPrefix} {r : RecTyping}
    (raw : WrittenPayload f q c t p r) (n : Fin 3) :
    p.call.receiverSlot ≠ (componentOfPrefix p r).physical n := by
  have recInfo := (raw.prefixExact.recursiveDeclarations r).mp raw.recursiveEntry
  obtain ⟨_,_,_,_,_,_,_,_,_,ret,rhs,_,_⟩ := recInfo
  have hr := raw.prefixExact.exactOccurrence.receiverSlot
  have hi := raw.prefixExact.exactOccurrence.itemSlot
  by_cases h : n = retNode
  · rw [h,hr]
    change receiverType q ≠ r.returnedSlot
    rw [ret]
    unfold receiverType returned
    omega
  · by_cases h' : n = rhsNode
    · rw [h',hr]
      change receiverType q ≠ r.rhsSlot
      rw [rhs]
      unfold receiverType rhsType
      omega
    · simp [ValueComponent.physical,h,h',componentOfPrefix,hr,hi,receiverType,itemType]

end SolvedReceiver584
end Yulang.GeneralDeclarativeI65.I72.SurfaceA1Goal570.S1.S2.RecursivePrincipal582
