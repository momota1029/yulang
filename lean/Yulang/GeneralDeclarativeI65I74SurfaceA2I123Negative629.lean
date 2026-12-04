import Yulang.GeneralDeclarativeI65I74SurfaceA2I123Bytes629

set_option maxRecDepth 15000
set_option maxHeartbeats 15000000
namespace Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.Fixtures

def missingFile : Source :=
  {file false with decls := (file false).decls.set 12 (.impl
    {endImpl false with outputs := [("out",.project "a" "ghost")]})}
def wrongBodyFile : Source :=
  {file true with decls := (file true).decls.set 8 (.impl
    {leftImpl true with body := some ("left_label",.ctor "rose" "one")})}
def wrongTypeFile : Source :=
  {file true with decls := (file true).decls.set 8 (.impl
    {leftImpl true with outputs := [("wrong",.ordinary (.named "rose"))]})}

theorem missing_member_bytes_canonical : Canonical undeclaredMember.toUTF8 15 missingFile := by
  refine ⟨?_,rfl,by decide,by decide,by decide,by decide⟩
  congr 1

theorem wrong_body_bytes_canonical : Canonical wrongExplicitBody.toUTF8 15 wrongBodyFile := by
  refine ⟨?_,rfl,by decide,by decide,by decide,by decide⟩
  congr 1

theorem wrong_type_bytes_canonical : Canonical wrongImplType.toUTF8 15 wrongTypeFile := by
  refine ⟨?_,rfl,by decide,by decide,by decide,by decide⟩
  congr 1

private theorem rejects_all {bytes : ByteArray} {f : Source} {q : Nat}
    (lex : Canonical bytes q f) (none : replay f q = Option.none) :
    (∀ c w, checkOriginal bytes q c w = false) ∧ (∀ c x, ¬ Authored f c x) := by
  constructor
  · intros; simp [checkOriginal,canonical_bytes_decode lex,none]
  · intro c x law
    obtain ⟨_,_,run⟩ := composed_authored_replay law
    rw [←lex.2.1,none] at run
    contradiction

theorem undeclared_projection_rejects_every_report_and_source_witness :
    (∀ c w, checkOriginal undeclaredMember.toUTF8 15 c w = false) ∧
      (∀ c x, ¬ Authored missingFile c x) :=
  rejects_all missing_member_bytes_canonical (by decide)

theorem incompatible_explicit_body_rejects_every_report_and_source_witness :
    (∀ c w, checkOriginal wrongExplicitBody.toUTF8 15 c w = false) ∧
      (∀ c x, ¬ Authored wrongBodyFile c x) :=
  rejects_all wrong_body_bytes_canonical (by decide)

theorem incompatible_explicit_type_rejects_every_report_and_source_witness :
    (∀ c w, checkOriginal wrongImplType.toUTF8 15 c w = false) ∧
      (∀ c x, ¬ Authored wrongTypeFile c x) :=
  rejects_all wrong_type_bytes_canonical (by decide)

end Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.Fixtures
