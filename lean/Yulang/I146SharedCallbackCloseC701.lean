import Yulang.I146SharedCallbackEmitterC701

/-! The ordinary grouped row closure specializes to the actual same-
identity mask of an arbitrary trace. The test covers all allocated sites,
including repeated fetches of the root row. -/
namespace Yulang.I146.C701.Callback

open Core.PresenceGeneration (CompTerm TyTerm RowTerm)
open Yulang.I143.C688
open Yulang.I146.C698.Shared
open Yulang.I146.C698.Shared.IR
open Yulang.I146.C698.Shared.Assembly
open Yulang.I145.C696.Readback (typeSlots)

variable {n key : Nat} {table : List (SymbolicCenter.Ref n)}

def wire (xs : List Nat) : List (Port n) :=
  xs.flatMap fun i => [.argument,.site i]

def wiring (key : Nat) (ps : List (Port n)) : List (Piece (Port n)) :=
  ps.map fun q => ⟨.param q,[key]⟩

theorem trace_flattens_to_common_mask (p : Trace table key) (j : Nat) :
    flatten (p.node j).effects =
      wiring key (wire (List.range' j p.count) : List (Port n)) := by
  induction p generalizing j with
  | leaf op ref look exact perm allowed b => rfl
  | pair l r il ir =>
    change flatten (l.node j).effects ++ flatten (r.node (j+l.count)).effects = _
    rw [il,ir]
    have range : List.range' j l.count ++ List.range' (j + l.count) r.count =
        List.range' j (l.count+r.count) := by
      simpa only [Nat.one_mul] using (List.range'_append (s := j) (step := 1) (m := l.count) (n := r.count))
    unfold wiring wire
    rw [← List.map_append,← List.flatMap_append,range]
    rfl

theorem gather_wiring_mask (key : Nat) (ports : List (Port n)) :
    gather [key] (wiring key ports) = some ports := by
  induction ports with
  | nil => rfl
  | cons q qs ih =>
    unfold wiring at ih ⊢
    simp [gather,ih,bind,Option.pure_def]

theorem trace_grouped (p : Trace table key) (j : Nat) :
    group (p.node j).effects = some ⟨[key],wire (List.range' j p.count)⟩ := by
  rw [group,trace_flattens_to_common_mask]
  have positive := count_positive p
  have shape : p.count = (p.count-1)+1 := by omega
  generalize mEq : p.count = m at shape ⊢
  rw [shape,List.range'_succ]
  change (do
    let hd ← some (⟨Name.param (Port.argument (n := n)),[key]⟩ : Piece (Port n))
    let ports ← gather hd.masked (wiring key (wire (j :: List.range' (j+1) (m-1)) : List (Port n)))
    return (⟨hd.masked,ports⟩ : Group (Port n))) = _
  simp only [bind,Option.bind_some,gather_wiring_mask,Option.pure_def]

theorem wire_uses_only_root_and_sites (a : Nat) (rest : List Nat) (q : Port n) :
    q ∈ wire (a::rest) ↔ q ∈ .argument :: (a::rest).map Port.site := by
  simp only [wire,List.mem_flatMap,List.mem_cons,List.not_mem_nil,or_false,List.mem_map]
  constructor
  · rintro ⟨k,mem,rfl | rfl⟩
    · exact .inl rfl
    · exact .inr ⟨k,mem,rfl⟩
  · rintro (eq | ⟨i,m,rfl⟩)
    · exact ⟨a,.inl rfl,.inl eq⟩
    · exact ⟨i,m,.inr rfl⟩

theorem port_equal_from_membership (a b : List (Port n))
    (eq : ∀ x, x ∈ a ↔ x ∈ b) : samePorts a b = true := by
  apply Bool.and_eq_true_iff.mpr
  exact ⟨List.all_eq_true.mpr (fun x h => List.contains_iff_mem.mpr ((eq x).mp h)),
    List.all_eq_true.mpr (fun x h => List.contains_iff_mem.mpr ((eq x).mpr h))⟩

theorem result_names_are_available (p : Trace table key) (j : Nat) :
    (typeSlots (p.node j).value).all allowedInResult = true := by
  induction p generalizing j with
  | leaf op ref look exact perm allowed b => rfl
  | pair a b ia ib =>
    change (typeSlots (a.node j).value ++ typeSlots (b.node (j+a.count)).value).all allowedInResult = true
    rw [List.all_append,ia,ib]
    rfl

def tailPort : RowTerm (Name (Port n)) := .var (.param .tail)

def boundCode (key : Nat) : RowTerm (Name (Port n)) := extend [key] tailPort

def required (key : Nat) (site : Nat) : Value n :=
  callRequirement (boundCode key) (callAt site)

def codeMeet (key : Nat) (sites : List Nat) : Value n :=
  match sites with
  | [] => .top
  | j::js => js.foldl (fun cur i => .inter cur (required key i)) (required key j)

def Trace.publicCode (p : Trace table key) : CompTerm (Name (Port n)) :=
  .pure (.arrow (codeMeet key (List.range' 0 p.count)) (boundCode key) (p.node 0).value tailPort)

def Trace.draft (p : Trace table key) : Draft n := ⟨List.replicate p.count key,p.publicCode⟩

theorem port_compiles_trace (p : Trace table key) :
    portDraft table p.input.ast = some p.draft := by
  change (do
    let (out,st) ← compile table [some rootInput] p.ast (base : Build n)
    let got ← close out st
    return (⟨st.permits,got⟩ : Draft n)) = _
  rw [actual_compile_trace p base []]
  simp only [bind,Option.bind_some]
  have state : p.onBuild (base : Build n) =
      ⟨p.count,(List.range' 0 p.count).map callAt,List.replicate p.count key⟩ := by
    simp [Trace.onBuild,base]
  rw [state]
  unfold close
  rw [show (base : Build n).next = 0 from rfl,trace_grouped]
  simp only [bind,Option.bind_some]
  have e : ∃ j tail, List.range' 0 p.count = j::tail := by
    have h := count_positive p
    refine ⟨0,List.range' 1 (p.count-1),?_⟩
    calc
      _ = List.range' 0 ((p.count-1)+1) := congrArg (List.range' 0 ·) (by omega)
      _ = _ := List.range'_succ
  obtain ⟨j,tail,ix⟩ := e
  have same : samePorts (wire (List.range' 0 p.count))
      (ports (⟨p.count,(List.range' 0 p.count).map callAt,List.replicate p.count key⟩ : Build n)) = true := by
    rw [ix]
    apply port_equal_from_membership
    intro q
    simpa only [ports,List.map_map,Function.comp_def,callAt] using wire_uses_only_root_and_sites j tail q
  rw [same,result_names_are_available]
  simp only [ix,Bool.and_self,ite_true,List.map_cons,Option.pure_def,Trace.draft,Trace.publicCode,codeMeet]
  simp only [Option.bind_some,List.foldl_map]
  rfl

end Yulang.I146.C701.Callback
