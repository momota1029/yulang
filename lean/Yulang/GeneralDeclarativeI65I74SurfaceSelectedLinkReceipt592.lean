import Yulang.GeneralDeclarativeI65I74SurfaceSelectedChildLinks592
import Yulang.GeneralDeclarativeI65I74SurfaceReferenceTransport589

/-! The exact lexical dependencies of a positively elected original
call. The candidate offer and the link inventory are separate premises
in this bridge. No claim that the old lowerers consume recorded links. -/
namespace Yulang.GeneralDeclarativeI65.I72.SurfaceA1Goal570.S1
namespace Lexical592
open S2 S2.S3 S2.S3.Acceptance589

def ReceiverSelfLinks (t : Tape) (a : ItemOrigin) : Prop :=
  match a with
  | .writtenEnum .. => True
  | .earlierReturn i .. => linksTo t i .selfCallee = [i] ∧ linksTo t i .selfArgument = [i]

def SelectedLinkReceipt (t : Tape) (q : Nat) (st : Stage)
    (r : SelectedReport) (a : ItemOrigin) (role : Nat) : Prop :=
  linksTo t q .methodRole = [role] ∧
  linksTo t q .receiverSource = [ownerOf a] ∧
  linksTo t r.rootBody.sourceDecl .implRole = [role] ∧
  ReceiverSelfLinks t a ∧ SelectedChildLinks t st r a

theorem typed_recursive_receiver_has_written_self_links
    {f : File} {q : Nat} {c : Call} {t : Tape} {a : ItemOrigin}
    (sc : SyntaxScope f) (tape : ExactTape f q c t) (h : WrittenItem f q c a) :
    ReceiverSelfLinks t a := by
  cases a with
  | writtenEnum i n tag => trivial
  | earlierReturn i name param arg =>
    cases shape : c.item.value with
    | variant n tag => simp only [WrittenItem,shape] at h
    | recCall n k =>
      have spec : n = name ∧ k = arg ∧ i < q ∧ SourceItem f (.recCall n k) (.inr i) ∧
          ∃ r, RecAt f i r ∧ r.name = n ∧ r.param = param := by
        simpa only [WrittenItem,shape] using h
      obtain ⟨r,loc,_,_⟩ := spec.2.2.2.2
      exact actual_recursive_binder_retains_exactly_its_own_self_links sc tape loc

theorem exact_positive_choice_matches_all_its_original_links
    {f : File} {q : Nat} {c : Call} {t : Tape} {p : TypedPrefix} {st : Stage} {s : Election}
    {r : SelectedReport} {d : Impl} {role : Nat} {name : String}
    (sc : SyntaxScope f) (ca : CallAt f q c) (tape : ExactTape f q c t)
    (ep : ExactPrefix f q c t p) (stage : ExactStage f q c p st)
    (root : RootRole f c role name) (loc : LookupImpl f s.rootOrdinal r.rootBody.sourceDecl d)
    (report : ExactSelectedReport f c s r.dictionary r) :
    SelectedLinkReceipt t q st r p.call.item role := by
  obtain ⟨_,_,item,_,one,_,_⟩ := positive_source_determines_one_role_item_and_election report.1
  have read := ep.exactOccurrence.itemOrigin
  have part := (typed_written_item_uses_actual_receiver_link tape ca read).2
  unfold SourceItem at part
  rw [one] at part
  have a : taggedOwnerOf p.call.item = item := List.mem_singleton.mp part
  have only : sourceItems f c.item.value = [taggedOwnerOf p.call.item] :=
    one.trans (congrArg (fun x => [x]) a.symm)
  have dec := positive_election_uses_the_actual_named_root_offer report.1 root only loc
  have roleDecl : RoleAt f role name c.method :=
    method_roster_membership_is_written_role.mp (root.symm ▸ List.mem_cons_self)
  refine ⟨?_,receiver_singleton_for_known_written_item tape ca read only,
    selected_impl_uses_the_call_roles_original_declaration sc tape loc dec.1 roleDecl,
    typed_recursive_receiver_has_written_self_links sc tape read,
    exact_elected_child_links_are_for_that_where_and_that_enum sc tape stage loc report read dec.2⟩
  rw [ordered_method_fiber_is_full_written_candidate_frontier tape ca,root]
  rfl

end Lexical592
end Yulang.GeneralDeclarativeI65.I72.SurfaceA1Goal570.S1
