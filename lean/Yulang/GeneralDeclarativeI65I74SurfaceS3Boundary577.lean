import Yulang.GeneralDeclarativeI65I74SurfaceS3Seed577
import Yulang.GeneralDeclarativeI65I74SurfaceS1MethodRivals573

set_option maxRecDepth 20000
set_option maxHeartbeats 15000000

namespace Yulang.GeneralDeclarativeI65.I72.SurfaceA1Goal570.S1.S2.S3.Boundary577
open SurfaceA1Goal570.Positive Seed577 Third575 MethodRivals573

/-- This is a consequence of the frozen output relation, not a producer
of the relation. Every original registry ordinal really has an output. -/
theorem original_ordinal_is_covered {f : File} {q : Nat} {c : Call}
    {p : TypedPrefix} {s : Stage} (exactness : ExactStage f q c p s)
    {i j : Nat} {d : Impl} (written : LookupImpl f i j d) :
    ∃ r, s.registry[i]? = some r ∧ r.source = j ∧ RegistryRow f j d r.declaration ∧
      r.rhs = d.rhs ∧ r.whereClause = d.prereq := by
  have bound : i < s.registry.length := by
    rw [exactness.registryLength]
    exact (List.getElem?_eq_some_iff.mp written).choose
  have hr : s.registry[i]? = some s.registry[i] :=
    List.getElem?_eq_some_iff.mpr ⟨bound,rfl⟩
  obtain ⟨d',loc,read,rhs,wherePart⟩ := exactness.exactRegistry i _ hr
  have same : (d',s.registry[i].source) = (d,j) := Option.some.inj (loc.symm.trans written)
  obtain ⟨hd,hj⟩ := Prod.mk.inj same
  subst d'
  exact ⟨s.registry[i],hr,hj,hj ▸ read,rhs,wherePart⟩

def AtActualInput (lower : Tape → Option Stage) (f : File) (q : Nat) (c : Call) : Prop :=
  ∃ t p s, Emit574.emit f q = some t ∧ ExactTape f q c t ∧
    Lower576.lower t = some p ∧ ExactPrefix f q c t p ∧
    lower t = some s ∧ ExactStage f q c p s

/-- Apply the *same* frozen theorem as a hypothesis to all real callers.
No statement here purports to construct its existential producer. -/
theorem four_actual_callers_apply_frozen_goal (target : SurfaceS3Goal577) :
    ∃ lower, AtActualInput lower seedFile 10 seedCall ∧
      AtActualInput lower captureFile 10 captureCall ∧
      AtActualInput lower thirdFile 10 thirdCall ∧
      AtActualInput lower fileWithTwoMethodRoles 11 actualCall := by
  obtain ⟨lower,h⟩ := target
  refine ⟨lower,h _ _ _ seed_scope seed_call,h _ _ _ capture_scope capture_call,
    h _ _ _ third_has_actual_syntax_and_call.1 third_has_actual_syntax_and_call.2,?_⟩
  exact h _ _ _ both_written_roles_are_in_scope_before_selection.1
    both_written_roles_are_in_scope_before_selection.2.1

def duplicateImpl : Impl :=
  ⟨"ShowAtom",.named "seed",none,"show_atom","x","u",⟨⟨454,462⟩,"shadow"⟩⟩

def shiftedCall : Call :=
  ⟨"result","show_pack",⟨510,534⟩,⟨⟨511,520⟩,.variant "seed" "one"⟩⟩

def duplicateFile : File :=
  ⟨"enum seed = one\nenum stone = pebble\n\nrole ShowAtom 'a:\n    our x.show_atom: () -> str\nimpl ShowAtom seed:\n    our x.show_atom u = \"seed\"\nimpl ShowAtom stone:\n    our x.show_atom u = \"stone\"\n\nrole ShowPack 'a:\n    our x.show_pack: () -> str\nimpl ShowPack (list 'a):\n    where 'a: ShowAtom\n    our xs.show_pack u = \"pack\"\n\nrole Keep 'a:\n    our x.keep: () -> str\nimpl Keep (list 'a):\n    our xs.keep u = \"kept\"\n\nimpl ShowAtom seed:\n    our x.show_atom u = \"shadow\"\n\nmy loop(n: int) = {next: loop n}\n\nmy result = [seed::one].show_pack ()\n",
    seedFile.statements.take 9 ++ [
    ⟨⟨410,462⟩,.implementation duplicateImpl⟩,
    ⟨⟨464,496⟩,.recursive ⟨"loop","n",⟨482,496⟩,"next","loop","n"⟩⟩,
    ⟨⟨498,534⟩,.invocation shiftedCall⟩]⟩

theorem duplicate_written_head_is_in_actual_scope :
    SyntaxScope duplicateFile ∧ CallAt duplicateFile 11 shiftedCall ∧
      LookupImpl duplicateFile 0 3 seedImpl0 ∧ LookupImpl duplicateFile 4 9 duplicateImpl :=
  ⟨by decide +kernel,rfl,rfl,rfl⟩

private theorem same_original_enum_key (i : Nat)
    (hd : DeclTypeAt duplicateFile i "seed") : i = 0 := by
  obtain ⟨tag,role⟩ := hd
  exact Coherence576.written_enum_owner_unique duplicate_written_head_is_in_actual_scope.1
    role (show EnumAt duplicateFile 0 "seed" "one" from rfl)

private theorem same_written_head_shape {d : GeneralDeclarations.Declaration}
    {i : Nat} {impl : Impl} (h : RegistryRow duplicateFile i impl d)
    (z : impl.head = .named "seed") : d.head = [.app (key 0) []] := by
  obtain ⟨pat,origin,e⟩ := h.2.2.1
  rw [z] at origin
  obtain ⟨j,decl,shape⟩ := origin
  rw [same_original_enum_key j decl] at shape
  rw [e,shape]

/-- Distinct literal impls with equal written head cannot be collapsed to
one registered declaration, whether or not a checker certifies either. -/
theorem same_head_impls_must_keep_both_slots {p : TypedPrefix} {s : Stage}
    (hs : ExactStage duplicateFile 11 shiftedCall p s) :
    ∃ a b, s.registry[0]? = some a ∧ s.registry[4]? = some b ∧
      a.source = 3 ∧ b.source = 9 ∧ a.declaration.head = b.declaration.head ∧
      a.declaration.id ≠ b.declaration.id ∧ a.rhs.value = "seed" ∧ b.rhs.value = "shadow" := by
  obtain ⟨a,la,oa,ra,ba,_⟩ := original_ordinal_is_covered hs duplicate_written_head_is_in_actual_scope.2.2.1
  obtain ⟨b,lb,ob,rb,bb,_⟩ := original_ordinal_is_covered hs duplicate_written_head_is_in_actual_scope.2.2.2
  refine ⟨a,b,la,lb,oa,ob,(same_written_head_shape ra rfl).trans
    (same_written_head_shape rb rfl).symm,?_,?_,?_⟩
  · rw [ra.1,rb.1]
    decide
  · rw [ba]; rfl
  · rw [bb]; rfl

theorem original_duplicate_also_applies_frozen_goal (target : SurfaceS3Goal577) :
    ∃ lower, AtActualInput lower duplicateFile 11 shiftedCall := by
  obtain ⟨l,h⟩ := target
  exact ⟨l,h _ _ _ duplicate_written_head_is_in_actual_scope.1
    duplicate_written_head_is_in_actual_scope.2.1⟩

/-- If a receipt is not certified, its original ordinal and all other
fields are still present. Its false bit is not a semantic mismatch. -/
theorem no_check_flag_drops_any_original_source {f : File} {q : Nat} {c : Call}
    {p : TypedPrefix} {s : Stage} (hs : ExactStage f q c p s)
    {i j : Nat} {d : Impl} (h : LookupImpl f i j d) :
    ∃ r, s.registry[i]? = some r ∧ r.source = j ∧
      r.certified = GD1FixedGoal557.verifyPositive558 s.bundle r.declaration
        (canonicalWire i r.declaration) := by
  obtain ⟨r,loc,addr,_⟩ := original_ordinal_is_covered hs h
  exact ⟨r,loc,addr,hs.exactCertificateFlags i r loc⟩

end Yulang.GeneralDeclarativeI65.I72.SurfaceA1Goal570.S1.S2.S3.Boundary577
