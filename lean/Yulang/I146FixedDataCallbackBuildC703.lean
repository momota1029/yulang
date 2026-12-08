import Yulang.I146FixedFamilyDataC703

/-! A genuine retained raw effect can accompany the callback trace in
one structural compile. The fixed and formal effects both reach the
same computed draft, without treating an unrelated head as captured. -/
namespace Yulang.I146.C703.Masks.Fixed

open Core.PresenceGeneration (RowTerm CompTerm)
open Yulang.I143.C688
open Yulang.I143.C689
open Yulang.I145.C696.Readback (typeSlots rowSlots)
open Yulang.I146.C698.Shared (Name)
open Yulang.I146.C698.Shared.Assembly
open Yulang.I146.C698.Shared.IR (RowIR Piece flatten renderPieces)
open Yulang.I146.C701.FamilyData (Expr)
open Yulang.I146.C701.Callback (callAt wire wire_uses_only_root_and_sites port_equal_from_membership)
open Yulang.I146.C703.Masks.Callback (Trace HasPermission)

variable {n : Nat} {table : List (SymbolicCenter.Ref n)}

def input (p : Trace table) (e : Expr table) : SymbolicEntry.Input n :=
  ⟨table,.lam (.pair p.ast e.ast)⟩

def combined (p : Trace table) (e : Expr table) : Node n :=
  (p.node 0).append .pair (dataNode e)

theorem callback_and_fixed_data_compile_together_in_lexical_order
    (p : Trace table) (e : Expr table) :
    compile table [some rootInput] (.pair p.ast e.ast) base = some (combined p e,p.onBuild base) := by
  simp only [compile,bind,Callback.actual_compile_uses_declared_identities_independently p base [],
    Option.bind_some,closed_data_really_compiles_without_adding_any_call,Option.pure_def]
  rfl

theorem partition_of_the_actual_pair_preserves_its_formal_port_list
    (p : Trace table) (e : Expr table) :
    partition (flatten (combined p e).effects) = (p.entries 0,flatten (dataNode e).effects) := by
  change partition (flatten (p.node 0).effects ++ flatten (dataNode e).effects) = _
  rw [partition_append,Callback.the_actual_ir_flattens_with_its_per_leaf_masks,
    partitioning_a_list_of_formal_pieces_only_returns_formal_rows,closed_family_data_contributes_only_the_fixed_pieces]
  simp

theorem fixed_value_port_safety (e : Expr table) :
    (typeSlots (dataNode e).value).all allowedInResult = true := by
  induction e with
  | lit _ | emptyRecord | request _ _ _ => rfl
  | pair l r L R =>
    change (typeSlots (dataNode l).value ++ typeSlots (dataNode r).value).all allowedInResult = true
    rw [List.all_append,L,R]
    rfl
  | variant _ _ A => exact A

theorem calls_are_still_the_original_trace_calls (p : Trace table) :
    (p.onBuild (base : Build n)).calls = callAt 0 :: (List.range' 1 (p.count-1)).map callAt := by
  have pos := Callback.count_positive p
  have range : List.range' 0 p.count = 0 :: List.range' 1 (p.count-1) := calc
    _ = List.range' 0 ((p.count-1)+1) := congrArg (List.range' 0 ·) (by omega)
    _ = _ := List.range'_succ
  change ([] ++ (List.range' 0 p.count).map callAt) = _
  rw [range]
  rfl

theorem both_paths_use_only_issued_ports (p : Trace table) :
    samePorts ((p.entries 0).map Prod.fst) (ports (p.onBuild (base : Build n))) = true := by
  have range : List.range' 0 p.count = 0 :: List.range' 1 (p.count-1) := by
    have pos := Callback.count_positive p
    calc
      _ = List.range' 0 ((p.count-1)+1) := congrArg (List.range' 0 ·) (by omega)
      _ = _ := List.range'_succ
  rw [Callback.only_the_allocated_argument_and_result_ports_occur,range]
  apply port_equal_from_membership
  intro q
  have got := wire_uses_only_root_and_sites (n := n) 0 (List.range' 1 (p.count-1)) q
  simpa only [ports,calls_are_still_the_original_trace_calls,List.map_cons,List.map_map,Function.comp_def,callAt] using got

def pairDraft (p : Trace table) (e : Expr table) (fixed : RowTerm (Name (Port n))) : Draft n :=
  ⟨p.keysReverse,completeCode (p.entries 0) fixed (callAt 0) ((List.range' 1 (p.count-1)).map callAt) (combined p e).value⟩

theorem direct_pair_emits_the_fixed_and_formal_draft
    (p : Trace table) (e : Expr table) (fixed : RowTerm (Name (Port n)))
    (got : renderPieces (flatten (dataNode e).effects) = some fixed) :
    Masks.Fixed.draft table (input p e).ast = some (pairDraft p e fixed) := by
  change (do
    let (nd,st) ← compile table [some rootInput] (.pair p.ast e.ast) (base : Build n)
    let code ← close nd st
    return (⟨st.permits,code⟩ : Draft n)) = _
  rw [callback_and_fixed_data_compile_together_in_lexical_order]
  have names :
      (typeSlots (combined p e).value).all allowedInResult = true := by
    change (typeSlots (p.node 0).value ++ typeSlots (dataNode e).value).all allowedInResult = true
    rw [List.all_append,Callback.the_traced_result_does_not_read_the_unbound_argument_or_tail p 0,fixed_value_port_safety]
    rfl
  simp only [bind,Option.bind_some,close,partition_of_the_actual_pair_preserves_its_formal_port_list,got,
    both_paths_use_only_issued_ports,names,Bool.and_self,ite_true,calls_are_still_the_original_trace_calls,Option.pure_def]
  change some (⟨p.keysReverse++[],(pairDraft p e fixed).code⟩ : Draft n) = _
  rw [List.append_nil]
  rfl

theorem raw_data_uses_no_visible_or_formal_effect_atom (e : Expr table)
    (x : Piece (Port n)) (seen : x ∈ flatten (dataNode e).effects) :
    ∃ k, x = ⟨.operation k,[]⟩ := by
  induction e with
  | lit _ | emptyRecord => cases seen
  | request op d found =>
    have same := List.mem_singleton.mp seen
    exact ⟨d.declaration,same⟩
  | pair l r L R =>
    have parts : x ∈ flatten (dataNode l).effects ++ flatten (dataNode r).effects := seen
    exact (List.mem_append.mp parts).elim L R
  | variant _ _ A => exact A seen

theorem raw_render_does_not_authorize_any_visible_head
    (ps : List (Piece (Port n))) (allRaw : ∀ x ∈ ps, ∃ k, x = ⟨.operation k,[]⟩)
    (row : RowTerm (Name (Port n))) (rendered : renderPieces ps = some row)
    (key : Nat) : Name.visible key ∉ rowSlots row := by
  induction ps generalizing row with
  | nil =>
    cases rendered
    intro impossible; cases impossible
  | cons x xs ih =>
    obtain ⟨k,rfl⟩ := allRaw x List.mem_cons_self
    cases r : renderPieces xs with
    | none => simp [renderPieces,Yulang.I146.C698.Shared.IR.Piece.read,r] at rendered
    | some rest =>
      have eq : some (.join (.var (.operation k)) rest) = some row := by
        simpa [renderPieces,Yulang.I146.C698.Shared.IR.Piece.read,r] using rendered
      obtain rfl := Option.some.inj eq.symm
      intro seen
      change Name.visible key ∈ Name.operation k :: rowSlots rest at seen
      rcases List.mem_cons.mp seen with first | later
      · cases first
      · exact ih (fun x m => allRaw x (List.mem_cons_of_mem _ m)) rest r later

end Yulang.I146.C703.Masks.Fixed
