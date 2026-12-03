import Yulang.GeneralDeclarativeI65I74SurfaceA2S1FrameEdges597

/-! S1 exit: the dependent where chain is physically under one independently
framed original owner. All reported children really occur in its local bytes. -/
namespace Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.S1.Frame597

open SurfaceA2Goal594
open SurfaceA1Goal570 (Span)
open File596

def localSpan (head : Frame) (s : Span) : Span :=
  ⟨s.startByte-head.span.startByte,s.endByte-head.span.startByte⟩

def ExactLocalChild (tape : List Frame) (head : Frame) (m : Mark) : Prop :=
  tape[m.owner]? = some head ∧ head.span = m.ownerSpan ∧
  head.span.startByte ≤ (rawSpanFor m).startByte ∧
  (rawSpanFor m).startByte ≤ (rawSpanFor m).endByte ∧
  (rawSpanFor m).endByte ≤ head.span.endByte ∧
  head.raw.toByteArray.extract (localSpan head (rawSpanFor m)).startByte
    (localSpan head (rawSpanFor m)).endByte = (rawSpelling m).toByteArray

theorem actual_source_origin_occurs_in_ordered_child_tape
    {b : ByteArray} {roots : List Frame} {children : List (Mark × Span)} {f : File}
    (verified : verifyFramedCst b roots children = some f)
    {m : Mark} (orig : SourceOrigin f m) :
    (m,rawSpanFor m) ∈ children := by
  rw [(verifyFramedCst_iff_written_owners_and_children.mp verified).2.2]
  exact List.mem_map.mpr ⟨m,(emit_origins_membership_iff f m).mpr orig,rfl⟩

theorem verified_child_has_exact_local_certificate
    {b : ByteArray} {roots : List Frame} {children : List (Mark × Span)} {f : File}
    (verified : verifyFramedCst b roots children = some f)
    {m : Mark} (inTape : (m,rawSpanFor m) ∈ children) :
    ∃ head, ExactLocalChild roots head m :=
  certified_child_rebases_to_its_independent_owner_slice verified inTape

theorem original_child_has_its_direct_cst_parent_tag {f : File} {m : Mark}
    (orig : SourceOrigin f m) : m.parent = m.site.directParent := by
  obtain ⟨_,_,_,_,eq⟩ := orig
  rw [eq]
  rfl

structure WhereChainAt (roots : List Frame) (children : List (Mark × Span))
    (head : Frame) (rhs field tail clause : Mark) : Prop where
  fieldAt : field.site = .whereArg
  tailAt : tail.site = .whereTail
  clauseAt : clause.site = .whereClause
  rhsParent : rhs.parent = .typeNamedArgument
  fieldParent : field.parent = .typeCallTail
  tailParent : tail.parent = .typeExpression
  clauseParent : clause.parent = .indentedBlock
  fieldSpan : localSpan head field.span = localSpan head rhs.enclosure
  tailSpan : localSpan head tail.span = localSpan head field.enclosure
  clauseSpan : localSpan head clause.span = localSpan head tail.enclosure
  allAt : ∀ k ∈ [rhs,field,tail,clause],
    k.owner = rhs.owner ∧ (k,rawSpanFor k) ∈ children ∧ ExactLocalChild roots head k

theorem certified_written_where_chain_is_under_one_original_owner
    {b : ByteArray} {roots : List Frame} {children : List (Mark × Span)} {f : File}
    (verified : verifyFramedCst b roots children = some f)
    {rhs : Mark} {s : Span} (observed : (rhs,s) ∈ children)
    (site : rhs.site = .whereRhs) :
    ∃ head field tail clause, WhereChainAt roots children head rhs field tail clause := by
  obtain ⟨auth,_,all⟩ := verifyFramedCst_iff_written_owners_and_children.mp verified
  rw [all] at observed
  obtain ⟨source,_⟩ := member_of_exact_children_is_source observed
  have rhsTape := actual_source_origin_occurs_in_ordered_child_tape verified source
  obtain ⟨head,headIs⟩ := verified_child_has_exact_local_certificate verified rhsTape
  obtain ⟨field,tail,clause,fo,to,co,fe,te,ce,fk,tk,ck,fs,ts,cs⟩ :=
    where_rhs_has_exact_same_owner_chain auth.2.1 source site
  have localChild (k : Mark) (same : k.owner = rhs.owner) (orig : SourceOrigin f k) :
      k.owner = rhs.owner ∧ (k,rawSpanFor k) ∈ children ∧ ExactLocalChild roots head k := by
    have hit := actual_source_origin_occurs_in_ordered_child_tape verified orig
    obtain ⟨other,witness⟩ := verified_child_has_exact_local_certificate verified hit
    have kLoc := witness.1
    rw [same] at kLoc
    have eq : other = head := Option.some.inj (kLoc.symm.trans headIs.1)
    exact ⟨same,hit,eq ▸ witness⟩
  have rhsPar : rhs.parent = .typeNamedArgument := by
    rw [original_child_has_its_direct_cst_parent_tag source,site]
    rfl
  have fieldPar : field.parent = .typeCallTail := by
    rw [original_child_has_its_direct_cst_parent_tag fo.1,fk]
    rfl
  have tailPar : tail.parent = .typeExpression := by
    rw [original_child_has_its_direct_cst_parent_tag to.1,tk]
    rfl
  have clausePar : clause.parent = .indentedBlock := by
    rw [original_child_has_its_direct_cst_parent_tag co.1,ck]
    rfl
  refine ⟨head,field,tail,clause,⟨fk,tk,ck,rhsPar,fieldPar,tailPar,clausePar,
    congrArg (localSpan head) fs,congrArg (localSpan head) ts,congrArg (localSpan head) cs,?_⟩⟩
  intro k mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with h|h|h|h <;> subst k
  · exact ⟨rfl,rhsTape,headIs⟩
  · exact localChild field fe fo.1
  · exact localChild tail te to.1
  · exact localChild clause ce co.1

theorem genuine_repeated_where_applies_both_full_chain_certificates :
    (∃ head field tail clause,
      WhereChainAt actualTwinOwners actualTwinChildren head genuineLeft field tail clause) ∧
    (∃ head field tail clause,
      WhereChainAt actualTwinOwners actualTwinChildren head genuineRight field tail clause) := by
  have accepted := genuine_fixture_applies_full_source_transfer.2
  exact ⟨certified_written_where_chain_is_under_one_original_owner accepted
      genuine_identical_decl_bodies_have_two_absolute_origins.2.2.2.2.2.1 rfl,
    certified_written_where_chain_is_under_one_original_owner accepted
      genuine_identical_decl_bodies_have_two_absolute_origins.2.2.2.2.2.2 rfl⟩


theorem both_genuine_where_chains_are_rooted_at_different_original_intervals :
    ∃ h₁ f₁ t₁ c₁ h₂ f₂ t₂ c₂,
      WhereChainAt actualTwinOwners actualTwinChildren h₁ genuineLeft f₁ t₁ c₁ ∧
      WhereChainAt actualTwinOwners actualTwinChildren h₂ genuineRight f₂ t₂ c₂ ∧
      h₁.span ≠ h₂.span := by
  obtain ⟨⟨x,f,t,c,hx⟩,⟨y,f',t',c',hy⟩⟩ :=
    genuine_repeated_where_applies_both_full_chain_certificates
  have left := (hx.allAt genuineLeft (by simp)).2.2.2.1
  have right := (hy.allAt genuineRight (by simp)).2.2.2.1
  refine ⟨x,f,t,c,y,f',t',c',hx,hy,?_⟩
  rw [left,right]
  decide


/-- The completed, scoped S1 boundary. The witness is produced from the
original bytes; all literal-where associations carry local physical
provenance before any raw inference equations can be supplied. -/
def ScopedS1SourceTransfer : Prop :=
  ∀ (b : ByteArray) (f : File), AuthoredFile b f →
    ∃ p, recoverLexicalTransfer b = some p ∧ p.file = f ∧
      verifyFramedCst b p.owners p.children = some f ∧
      ∀ (m : Mark) (s : Span), (m,s) ∈ p.children → m.site = .whereRhs →
        ∃ head field tail clause, WhereChainAt p.owners p.children head m field tail clause

theorem scoped_s1_source_transfer_holds : ScopedS1SourceTransfer := by
  intro b f auth
  let transfer : LexicalTransfer := ⟨f,rowFrames f.rows,expectedRawOrder f⟩
  have hit : recoverLexicalTransfer b = some transfer :=
    recoverLexicalTransfer_iff_original_reference.mpr ⟨auth,rfl,rfl⟩
  have verified : verifyFramedCst b transfer.owners transfer.children = some f :=
    syntax_transfer_can_be_checked_again_without_any_supplied_file hit
  refine ⟨transfer,hit,rfl,verified,?_⟩
  intro m s mem site
  exact certified_written_where_chain_is_under_one_original_owner verified mem site

theorem scoped_s1_exit_is_applied_to_actual_independent_fixture :
    ∃ p, recoverLexicalTransfer actualTwinText.toByteArray = some p ∧
      p.file = twinReferenceFile ∧
      verifyFramedCst actualTwinText.toByteArray p.owners p.children = some twinReferenceFile ∧
      ∀ (m : Mark) (s : Span), (m,s) ∈ p.children → m.site = .whereRhs →
        ∃ head field tail clause, WhereChainAt p.owners p.children head m field tail clause :=
  scoped_s1_source_transfer_holds _ _ genuine_fixture_supplies_every_s1_premise.1

end Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.S1.Frame597
