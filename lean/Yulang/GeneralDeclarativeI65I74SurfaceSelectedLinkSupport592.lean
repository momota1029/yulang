import Yulang.GeneralDeclarativeI65I74SurfaceSelectedLinkReceipt592

/-! Selection-local evidence is invariant under edits outside its
addresses. A complete exact tape imposes a strictly stronger condition. -/
namespace Yulang.GeneralDeclarativeI65.I72.SurfaceA1Goal570.S1
namespace Lexical592

open S2 S2.S3

def chosenSites (q : Nat) (r : SelectedReport) (a : ItemOrigin) : List (Nat × LinkSite) :=
  [(q,.methodRole),(q,.receiverSource),(r.rootBody.sourceDecl,.implRole),
    (r.rootBody.sourceDecl,.whereRole),(r.rootBody.sourceDecl,.whereBinder)] ++
  (match a with
  | .writtenEnum .. => []
  | .earlierReturn i .. => [(i,.selfCallee),(i,.selfArgument)]) ++
  (match r.child with
  | none => []
  | some (_,_,b) => [(b.sourceDecl,.implRole),(b.sourceDecl,.rigidHead)])

theorem selected_link_receipt_only_reads_the_listed_fibers
    {t u : Tape} {q : Nat} {st : Stage} {r : SelectedReport} {a : ItemOrigin} {role : Nat}
    (same : ∀ i site, (i,site) ∈ chosenSites q r a → linksTo t i site = linksTo u i site) :
    SelectedLinkReceipt t q st r a role ↔ SelectedLinkReceipt u q st r a role := by
  unfold SelectedLinkReceipt
  have m := same q .methodRole (by simp [chosenSites])
  have ce := same q .receiverSource (by simp [chosenSites])
  have im := same r.rootBody.sourceDecl .implRole (by simp [chosenSites])
  have wr := same r.rootBody.sourceDecl .whereRole (by simp [chosenSites])
  have wb := same r.rootBody.sourceDecl .whereBinder (by simp [chosenSites])
  rw [m,ce,im]
  suffices self : ReceiverSelfLinks t a ↔ ReceiverSelfLinks u a by
    rw [self]
    suffices ch : SelectedChildLinks t st r a ↔ SelectedChildLinks u st r a by rw [ch]
    cases h : r.child with
    | none => simp [SelectedChildLinks,h,wr,wb]
    | some child =>
      rcases child with ⟨o,span,b⟩
      have ch := same b.sourceDecl .implRole (by simp [chosenSites,h])
      have nm := same b.sourceDecl .rigidHead (by simp [chosenSites,h])
      simp [SelectedChildLinks,h,wr,wb,ch,nm]
  cases ha : a with
  | writtenEnum i n tag => rfl
  | earlierReturn i name param arg =>
    have selfCall := same i .selfCallee (by simp [chosenSites,ha])
    have selfArg := same i .selfArgument (by simp [chosenSites,ha])
    simp [ReceiverSelfLinks,selfCall,selfArg]

def dropOneLink (t : Tape) (a : Link) : Tape :=
  {t with links := t.links.filter (fun b => decide (b ≠ a))}

theorem dropping_a_link_of_another_owner_keeps_this_fiber
    (t : Tape) (a : Link) (i : Nat) (site : LinkSite) (different : a.owner ≠ i) :
    linksTo (dropOneLink t a) i site = linksTo t i site := by
  unfold linksTo dropOneLink
  simp only
  rw [List.filter_filter]
  have same : (fun b : Link => decide (b.owner = i ∧ b.site = site) && decide (b ≠ a)) =
      (fun b : Link => decide (b.owner = i ∧ b.site = site)) := by
    funext b
    by_cases eq : b = a
    · subst b
      simp [different]
    · simp [eq]
  rw [same]

end Lexical592
end Yulang.GeneralDeclarativeI65.I72.SurfaceA1Goal570.S1
