import Yulang.GeneralDeclarativeI65I74SurfaceA2I122Defaults628

namespace Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I122.Fixtures

set_option maxRecDepth 10000
set_option maxHeartbeats 15000000

def container : RoleDecl := ⟨"Container",some ("item",some "rose"),"mark","str",
  some ("mark",.literal "既定")⟩
def wrap : RoleDecl := ⟨"Wrap",some ("out",none),"make","out",none⟩
def finish : RoleDecl := ⟨"Finish",none,"finish","str",none⟩
def stone : ImplDecl := ⟨"Container",.named "stone",none,some ("item",.named "amber"),none⟩
def seedDef : ImplDecl := ⟨"Container",.named "seed",none,none,none⟩
def seedExplicit : ImplDecl := ⟨"Container",.named "seed",none,some ("item",.named "amber"),
  some ("mark",.literal "明示")⟩
def headImpl (nominal : String) : ImplDecl :=
  ⟨"Wrap",.listVar "a",some ("a","Container"),some ("out",.listProj "a" "item"),
   some ("make",.listCtor nominal "one")⟩
def endImpl : ImplDecl := ⟨"Finish",.listVar "q",none,none,some ("finish",.literal "finished")⟩
def producer : Call := ⟨"prepared",.singleton "seed" "one","make"⟩
def consumer : Call := ⟨"final",.bound "prepared","finish"⟩

def doc (d : ImplDecl) (ty : String) : Document :=
  ⟨[.enum "seed" "one",.enum "stone" "one",.enum "rose" "one",.enum "amber" "one",
    .role container,.role wrap,.role finish,.implementation stone,.implementation d,
    .implementation (headImpl ty),.implementation endImpl],producer,consumer⟩
def fDefault : Document := doc seedDef "rose"
def fExplicit : Document := doc seedExplicit "amber"
def missingMember : Document :=
  ⟨fDefault.decls.set 9 (.implementation
      {headImpl "rose" with assoc := some ("out",.listProj "a" "missing")}),producer,consumer⟩
def mismatchedBody : Document := doc
  {seedExplicit with methodBody := some ("mark",.listCtor "amber" "one")} "amber"

def claim : Claim := ⟨11,12,9,8,10⟩

def typeD : TypeEvidence := ⟨"rose","one",2,⟨4,roleAssocOrigin fDefault 4 container "item" "rose",true⟩⟩
def bodyD : BodyEvidence := ⟨"既定",⟨4,roleBodyOrigin fDefault 4 container "mark" (.literal "既定"),true⟩⟩
def typeE : TypeEvidence := ⟨"amber","one",3,⟨8,
  implAssocOrigin fExplicit 8 seedExplicit "item" "amber",false⟩⟩
def bodyE : BodyEvidence := ⟨"明示",⟨8,implBodyOrigin fExplicit 8 seedExplicit "mark" (.literal "明示"),false⟩⟩
def bodyNext (f : Document) : BodyEvidence :=
  ⟨"finished",⟨10,implBodyOrigin f 10 endImpl "finish" (.literal "finished"),false⟩⟩

def defaultOrigin : Originals := ⟨"seed","one",0,headImpl "rose",wrap,5,"a","Container","out","item",
  seedDef,container,4,typeD,bodyD,endImpl,finish,6,bodyNext fDefault⟩
def explicitOrigin : Originals := ⟨"seed","one",0,headImpl "amber",wrap,5,"a","Container","out","item",
  seedExplicit,container,4,typeE,bodyE,endImpl,finish,6,bodyNext fExplicit⟩

def defaultText : String := "enum seed = one\n\nenum stone = one\n\nenum rose = one\n\nenum amber = one\n\nrole Container 'x:\n    type item = rose\n    our x.mark: () -> str\n    our x.mark u = \"既定\"\n\nrole Wrap 'x:\n    type out\n    our x.make: () -> out\n\nrole Finish 'x:\n    our x.finish: () -> str\n\nimpl Container stone:\n    type item = amber\n\nimpl Container seed\n\nimpl Wrap (list 'a):\n    where 'a: Container\n    type out = list 'a::item\n    our x.make u = [rose::one]\n\nimpl Finish (list 'q):\n    our x.finish u = \"finished\"\n\nmy prepared = [seed::one].make ()\nmy final = prepared.finish ()\n"
def explicitText : String := "enum seed = one\n\nenum stone = one\n\nenum rose = one\n\nenum amber = one\n\nrole Container 'x:\n    type item = rose\n    our x.mark: () -> str\n    our x.mark u = \"既定\"\n\nrole Wrap 'x:\n    type out\n    our x.make: () -> out\n\nrole Finish 'x:\n    our x.finish: () -> str\n\nimpl Container stone:\n    type item = amber\n\nimpl Container seed:\n    type item = amber\n    our x.mark u = \"明示\"\n\nimpl Wrap (list 'a):\n    where 'a: Container\n    type out = list 'a::item\n    our x.make u = [amber::one]\n\nimpl Finish (list 'q):\n    our x.finish u = \"finished\"\n\nmy prepared = [seed::one].make ()\nmy final = prepared.finish ()\n"
def missingText : String := "enum seed = one\n\nenum stone = one\n\nenum rose = one\n\nenum amber = one\n\nrole Container 'x:\n    type item = rose\n    our x.mark: () -> str\n    our x.mark u = \"既定\"\n\nrole Wrap 'x:\n    type out\n    our x.make: () -> out\n\nrole Finish 'x:\n    our x.finish: () -> str\n\nimpl Container stone:\n    type item = amber\n\nimpl Container seed\n\nimpl Wrap (list 'a):\n    where 'a: Container\n    type out = list 'a::missing\n    our x.make u = [rose::one]\n\nimpl Finish (list 'q):\n    our x.finish u = \"finished\"\n\nmy prepared = [seed::one].make ()\nmy final = prepared.finish ()\n"
def mismatchText : String := "enum seed = one\n\nenum stone = one\n\nenum rose = one\n\nenum amber = one\n\nrole Container 'x:\n    type item = rose\n    our x.mark: () -> str\n    our x.mark u = \"既定\"\n\nrole Wrap 'x:\n    type out\n    our x.make: () -> out\n\nrole Finish 'x:\n    our x.finish: () -> str\n\nimpl Container stone:\n    type item = amber\n\nimpl Container seed:\n    type item = amber\n    our x.mark u = [amber::one]\n\nimpl Wrap (list 'a):\n    where 'a: Container\n    type out = list 'a::item\n    our x.make u = [amber::one]\n\nimpl Finish (list 'q):\n    our x.finish u = \"finished\"\n\nmy prepared = [seed::one].make ()\nmy final = prepared.finish ()\n"

theorem default_canonical : Canonical defaultText.toUTF8 12 fDefault := by
  refine ⟨?_,rfl,by decide,by decide,by decide⟩
  congr 1

theorem explicit_canonical : Canonical explicitText.toUTF8 12 fExplicit := by
  refine ⟨?_,rfl,by decide,by decide,by decide⟩
  congr 1

theorem missing_canonical : Canonical missingText.toUTF8 12 missingMember := by
  refine ⟨?_,rfl,by decide,by decide,by decide⟩
  congr 1

theorem mismatch_canonical : Canonical mismatchText.toUTF8 12 mismatchedBody := by
  refine ⟨?_,rfl,by decide,by decide,by decide⟩
  congr 1

theorem default_authored : Authored fDefault claim defaultOrigin := by
  refine {
    producerAt := rfl
    consumerAt := rfl
    producerShape := rfl
    consumerShape := rfl
    distinctBindings := by decide
    seed := (enum_lookup_iff fDefault "seed" "one" 0).mp (by decide)
    parentElection := (selected_iff fDefault (.listMethod "make") 9).mp (by decide)
    parent := rfl
    parentRole := (role_lookup_iff fDefault "Wrap" 5 wrap).mp (by decide)
    parentHead := rfl
    scope := rfl
    projection := rfl
    outerSignature := rfl
    outerReturns := rfl
    noParentDefaultBody := rfl
    outerBody := rfl
    onlyProjection := (projection_scope_iff fDefault 9).mp (by decide)
    holderRole := (role_lookup_iff fDefault "Container" 4 container).mp (by decide)
    holderMember := ⟨some "rose",rfl⟩
    childElection := (selected_iff fDefault (.child "Container" "seed") 8).mp (by decide)
    child := rfl
    childNoScope := rfl
    typeChoice := ?_
    bodyChoice := ?_
    nextElection := (selected_iff fDefault (.listMethod "finish") 10).mp (by decide)
    next := rfl
    nextRole := (role_lookup_iff fDefault "Finish" 6 finish).mp (by decide)
    noNextType := rfl
    noNextScope := rfl
    noNextOutput := rfl
    nextBodyChoice := ?_ }

  · exact ⟨(closed_default_iff fDefault container).mp (by decide),
      (enum_lookup_iff fDefault "rose" "one" 2).mp (by decide),
      Or.inr ⟨rfl,rfl,rfl⟩⟩
  · exact ⟨rfl,(literal_default_iff container).mp (by decide),Or.inr ⟨rfl,rfl,rfl⟩⟩
  · exact ⟨rfl,(literal_default_iff finish).mp (by decide),Or.inl ⟨rfl,rfl⟩⟩

theorem explicit_authored : Authored fExplicit claim explicitOrigin := by
  refine {
    producerAt := rfl
    consumerAt := rfl
    producerShape := rfl
    consumerShape := rfl
    distinctBindings := by decide
    seed := (enum_lookup_iff fExplicit "seed" "one" 0).mp (by decide)
    parentElection := (selected_iff fExplicit (.listMethod "make") 9).mp (by decide)
    parent := rfl
    parentRole := (role_lookup_iff fExplicit "Wrap" 5 wrap).mp (by decide)
    parentHead := rfl
    scope := rfl
    projection := rfl
    outerSignature := rfl
    outerReturns := rfl
    noParentDefaultBody := rfl
    outerBody := rfl
    onlyProjection := (projection_scope_iff fExplicit 9).mp (by decide)
    holderRole := (role_lookup_iff fExplicit "Container" 4 container).mp (by decide)
    holderMember := ⟨some "rose",rfl⟩
    childElection := (selected_iff fExplicit (.child "Container" "seed") 8).mp (by decide)
    child := rfl
    childNoScope := rfl
    typeChoice := ?_
    bodyChoice := ?_
    nextElection := (selected_iff fExplicit (.listMethod "finish") 10).mp (by decide)
    next := rfl
    nextRole := (role_lookup_iff fExplicit "Finish" 6 finish).mp (by decide)
    noNextType := rfl
    noNextScope := rfl
    noNextOutput := rfl
    nextBodyChoice := ?_ }

  · exact ⟨(closed_default_iff fExplicit container).mp (by decide),
      (enum_lookup_iff fExplicit "amber" "one" 3).mp (by decide),
      Or.inl ⟨some "rose",rfl,rfl,rfl⟩⟩
  · exact ⟨rfl,(literal_default_iff container).mp (by decide),Or.inl ⟨rfl,rfl⟩⟩
  · exact ⟨rfl,(literal_default_iff finish).mp (by decide),Or.inl ⟨rfl,rfl⟩⟩

theorem both_real_sources_apply_to_fixed_target (h : ScopedCanonicalProjectionDefaultsI122) :
    (∃ w, ExactWire fDefault claim defaultOrigin w ∧
      checkOriginal defaultText.toUTF8 12 claim w = true) ∧
    (∃ w, ExactWire fExplicit claim explicitOrigin w ∧
      checkOriginal explicitText.toUTF8 12 claim w = true) :=
  ⟨(h defaultText.toUTF8 12).1 fDefault default_canonical claim defaultOrigin default_authored,
    (h explicitText.toUTF8 12).1 fExplicit explicit_canonical claim explicitOrigin explicit_authored⟩

end Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I122.Fixtures
