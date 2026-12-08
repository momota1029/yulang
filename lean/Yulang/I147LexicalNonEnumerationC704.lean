import Yulang.I147FrozenResidualContractC704

/-! The fixed source decoder does not enumerate the two authored
captured family controls. An arbitrary finite client tree and arbitrary
aligned resolver entries have a source certificate, with any record tag. -/
namespace Yulang.I147.C704.Source

open Yulang.I143.C688
open Yulang.I143.C689
open Yulang.I146.C701.Send (Sites)
open Yulang.I146.C702.Records.UseModel (Tree)
open Yulang.I146.C702.Records.Policy.Trees (ast)
open Yulang.I146.C703
open Yulang.I144.C690.Fragment (Program)
open FamilyBoundary (Mode)

variable {n : Nat} {table : List (SymbolicCenter.Ref n)}

theorem aligned_send_recovers_the_authored_sites (p : Sites table) :
    alignedSend table p.input.ast = some ⟨p,rfl⟩ := by
  let site : SymbolicEntry.Sites := ⟨p.request,p.handler⟩
  let a : SymbolicEntry.Alternative n := ⟨p.ref,site,p.input.ast⟩
  have found : SymbolicEntry.discover p.input = some a :=
    (SymbolicEntry.discover_exact _ _).mpr ⟨rfl,rfl,p.sends,p.handles⟩
  unfold alignedSend
  change (match h : SymbolicEntry.discover p.input with
    | none => none
    | some q =>
      have sound := (SymbolicEntry.discover_exact p.input q).mp h
      some (⟨⟨q.sites.request,q.sites.handler,q.active,sound.2.2.1,sound.2.2.2⟩,sound.1.symm⟩ :
        {r : Sites table // r.input.ast = p.input.ast}))
    = some ⟨p,rfl⟩
  split
  · rename_i none
    rw [none] at found
    contradiction
  · rename_i q returned
    obtain rfl := Option.some.inj (returned.symm.trans found)
    cases p
    rfl

theorem paired_family_client_recovers_its_entire_tree_and_both_sites
    (m : Mode) (t : Tree) (p : Sites table) :
    readPair table m (m.core t p) = some ⟨t,p,rfl⟩ := by
  simp only [Mode.core,readPair,dite_true,bind,finite_lexical_clients_round_trip,
    aligned_send_recovers_the_authored_sites,Option.bind_some,Option.pure_def]

theorem every_structurally_aligned_family_client_has_a_source_scope_certificate
    (m : Mode) (t : Tree) (p : Sites table) :
    familyScope (m.input t p) = true := by
  have bindId : identityBinder Capture.idAst = some ⟨rfl⟩ := rfl
  cases m with
  | id =>
    change (do
      let ⟨_⟩ ← identityBinder Capture.idAst
      let ⟨u,v,w⟩ ← readPair table .id (Mode.id.core t p)
      return (⟨.id,u,v,congrArg (fun core => (⟨table,.lam (.letE Capture.idAst core)⟩ : SymbolicEntry.Input n)) w⟩ : FamilyPlan (Mode.id.input t p))).isSome = true
    simp only [bind,bindId,Option.bind_some,paired_family_client_recovers_its_entire_tree_and_both_sites,
      Option.pure_def,Option.isSome_some]
  | record k =>
    have recBinder : readRecordBinder table (Capture.Lambda (Mode.fields (table := table) k)) =
        some ⟨k,rfl⟩ := rfl
    simp only [familyScope,Mode.input,Mode.within,decodeFamily,bind,bindId,recBinder,
      Option.bind_some,paired_family_client_recovers_its_entire_tree_and_both_sites,Option.pure_def,Option.isSome_some]

theorem every_finite_value_let_tree_is_decoded_without_using_inference (t : Tree) :
    decodeValueLet (valueInput t) = some ⟨t,rfl⟩ := by
  simp only [valueInput,decodeValueLet,Capture.idAst,identityBinder,bind,
    finite_lexical_clients_round_trip,Option.bind_some,Option.pure_def]


open Yulang.I144.C690.Fragment (Binder expr variables labels)

theorem finite_client_tree_uses_only_its_own_ordinary_let_binder
    (ops : Nat) (ctx : List Binder) (t : Tree) :
    expr ops (.ordinary::ctx) false (ast t) = true := by
  induction t with
  | value => rfl
  | call _ => rfl
  | pair l r L R => simp only [ast,expr,L,R,Bool.and_self]

theorem aligned_family_input_passes_the_old_constructor_grammar
    (m : Mode) (t : Tree) (p : Sites table)
    (agree : ∀ d ∈ table, ∀ e ∈ table, d.declaration = e.declaration → d.center = e.center) :
    Yulang.I144.C690.Fragment.family (m.input t p) = true := by
  have getR := (List.getElem?_eq_some_iff.mp p.sends).1
  have getH := (List.getElem?_eq_some_iff.mp p.handles).1
  have all : table.all (fun d => table.all (fun e => decide
      (d.declaration = e.declaration → d.center = e.center))) = true := by
    apply List.all_eq_true.mpr
    intro d here
    apply List.all_eq_true.mpr
    intro e there
    exact decide_eq_true (agree d here e there)
  change (expr table.length [] false (m.input t p).ast && _) = true
  rw [Bool.and_eq_true_iff]
  refine ⟨?_,all⟩
  cases m with
  | id =>
    simp [Mode.input,Mode.within,Mode.core,Capture.idAst,expr,
      finite_client_tree_uses_only_its_own_ordinary_let_binder,Sites.input,SymbolicEntry.author,
      Mode.rootIndex,getR,getH,variables]
  | record k =>
    simp [Mode.input,Mode.within,Mode.core,Capture.idAst,Mode.fields,Capture.Lambda,Capture.source,expr,
      finite_client_tree_uses_only_its_own_ordinary_let_binder,Sites.input,SymbolicEntry.author,
      Mode.rootIndex,getR,getH,variables,labels,Capture.Field.ast]

theorem every_aligned_family_input_in_a_coherent_table_enters_the_fixed_fragment
    (m : Mode) (t : Tree) (p : Sites table)
    (agree : ∀ d ∈ table, ∀ e ∈ table, d.declaration = e.declaration → d.center = e.center) :
    Fixed.FPrime (Program.family (s := s) (m.input t p)) := by
  change (Yulang.I144.C690.Fragment.family (m.input t p) &&
    (ResumePilot.admittedScope (Program.family (s := s) (m.input t p)) ||
      familyScope (m.input t p))) = true
  rw [aligned_family_input_passes_the_old_constructor_grammar m t p agree,
    every_structurally_aligned_family_client_has_a_source_scope_certificate m t p]
  cases ResumePilot.admittedScope (Program.family (s := s) (m.input t p)) <;> rfl

theorem every_finite_value_let_client_enters_the_fixed_fragment (t : Tree) :
    Fixed.FPrime (Program.ground (n := n) (valueInput t)) := by
  have written := every_finite_value_let_tree_is_decoded_without_using_inference t
  have base : Yulang.I144.C690.Fragment.ground (valueInput t) = true := by
    simp [Yulang.I144.C690.Fragment.ground,valueInput,Capture.idAst,expr,variables,
      finite_client_tree_uses_only_its_own_ordinary_let_binder]
  change (Yulang.I144.C690.Fragment.ground (valueInput t) &&
    (ResumePilot.admittedScope (Program.ground (n := n) (valueInput t)) ||
      scalarPublicScope (valueInput t) || lexicalScope (valueInput t))) = true
  have seen : lexicalScope (valueInput t) = true := by
    simp only [lexicalScope,written,Option.isSome_some,Bool.or_true]
  rw [base,seen]
  cases (ResumePilot.admittedScope (Program.ground (n := n) (valueInput t)) ||
    scalarPublicScope (valueInput t)) <;> rfl


open Yulang.I144.C690.Interface (Typed)
open Yulang.I146.C702.Records.UseModel (Args model)
open Yulang.I145.C697.Arrow (fnValue)
open Yulang.I144.C690.FamilySemantics (productComp)
open Yulang.I143.C679.LetEta (pure comp_refl)
open Common (rowEmpty)

def finite_use_has_a_model_witness : (t : Tree) → Args t
  | .value => .value (pure (.base .unit))
  | .call base => .call base
  | .pair l r => .pair (finite_use_has_a_model_witness l) (finite_use_has_a_model_witness r)

theorem arbitrary_finite_value_lets_really_return_one_exact_scheme (t : Tree) :
    let p := Program.ground (n := n) (valueInput t)
    ∃ a, Fixed.run p = .returned [a] ∧ ∀ v out, Typed p v out ↔ a.Up v out := by
  let p := Program.ground (n := n) (valueInput t)
  let w := finite_use_has_a_model_witness t
  let y := model id w
  have live : Typed p () y := (value_let_has_the_independent_client_model t y).mpr ⟨w,comp_refl _⟩
  obtain ⟨a,_,actual,equiv⟩ := Fixed.inside_live_source_consumes_the_actual_packet_with_all_models
    p (every_finite_value_let_client_enters_the_fixed_fragment t) ⟨(),y,live⟩
  exact ⟨a,actual,fun v out => (Yulang.I144.C690.Rejection.deferred_models _ v out).symm.trans (equiv v out)⟩

theorem arbitrary_aligned_family_clients_really_return_one_exact_scheme
    (m : Mode) (t : Tree) (sites : Sites table)
    (agree : ∀ d ∈ table, ∀ e ∈ table, d.declaration = e.declaration → d.center = e.center) :
    let p := Program.family (s := s) (m.input t sites)
    ∃ a, Fixed.run p = .returned [a] ∧ ∀ v out, Typed p v out ↔ a.Up v out := by
  let p := Program.family (s := s) (m.input t sites)
  let v : Fin n → Common.Ty := fun _ => .base .unit
  let w := finite_use_has_a_model_witness t
  let y := fnValue (FamilyBoundary.bound sites v)
    (productComp (model (m.body (table := table) v) w) (FamilyBoundary.sent sites v)) rowEmpty
  have live : Typed p v y :=
    (FamilyBoundary.entire_source_lambda_has_an_independent_public_model m t sites v y).mpr ⟨w,comp_refl _⟩
  obtain ⟨a,_,actual,equiv⟩ := Fixed.inside_live_source_consumes_the_actual_packet_with_all_models
    p (every_aligned_family_input_in_a_coherent_table_enters_the_fixed_fragment m t sites agree) ⟨v,y,live⟩
  exact ⟨a,actual,fun z out => (Yulang.I144.C690.Rejection.deferred_models _ z out).symm.trans (equiv z out)⟩

end Yulang.I147.C704.Source
