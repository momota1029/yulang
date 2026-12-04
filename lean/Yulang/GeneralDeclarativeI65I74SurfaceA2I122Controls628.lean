import Yulang.GeneralDeclarativeI65I74SurfaceA2I122Fixtures628

namespace Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I122.Fixtures

def missingRoot : ImplDecl :=
  {headImpl "rose" with assoc := some ("out",.listProj "a" "missing")}

def wrongSeedBody : ImplDecl :=
  {seedExplicit with methodBody := some ("mark",.listCtor "amber" "one")}

/-- Source absence, not merely a failed executable test. No other
claim or invented source witness escapes the missing member. -/
theorem undeclared_projection_has_no_authored_witness :
    ∀ c a, ¬ Authored missingMember c a := by
  intro c a h
  have sel := (selected_iff _ _ _).mpr h.parentElection
  have known : selected (tape missingMember (.listMethod missingMember.producer.method)) = some 9 :=
    by decide
  have ci : c.parent = 9 := Option.some.inj (sel.symm.trans known)
  have vp : WrittenImpl missingMember 9 missingRoot := rfl
  have atp := h.parent
  rw [ci] at atp
  have impl : a.parentImpl = missingRoot :=
    Decl.implementation.inj (Option.some.inj (atp.symm.trans vp))
  have mem := h.projection
  have scope := h.scope
  rw [impl] at mem scope
  have sameMem : "missing" = a.member := by
    exact (TyRhs.listProj.inj (Prod.mk.inj (Option.some.inj mem)).2).2
  have sameRole : "Container" = a.childName := (Prod.mk.inj (Option.some.inj scope)).2
  have find := (role_lookup_iff _ _ _ _).mpr h.holderRole
  rw [←sameRole] at find
  have actual : roleAt missingMember "Container" = some (4,container) := by decide
  have holder : a.holder = container := (Prod.mk.inj (Option.some.inj (find.symm.trans actual))).2
  obtain ⟨defaultTy,member⟩ := h.holderMember
  rw [holder,←sameMem] at member
  have impossible : "item" = "missing" := (Prod.mk.inj (Option.some.inj member)).1
  contradiction

/-- The explicit body must match the written str signature; its
presence prevents falling back to the valid role default. -/
theorem mismatched_explicit_body_has_no_authored_witness :
    ∀ c a, ¬ Authored mismatchedBody c a := by
  intro c a h
  have sel := (selected_iff _ _ _).mpr h.parentElection
  have known : selected (tape mismatchedBody (.listMethod mismatchedBody.producer.method)) = some 9 :=
    by decide
  have ci : c.parent = 9 := Option.some.inj (sel.symm.trans known)
  have vp : WrittenImpl mismatchedBody 9 (headImpl "amber") := rfl
  have atp := h.parent
  rw [ci] at atp
  have impl : a.parentImpl = headImpl "amber" :=
    Decl.implementation.inj (Option.some.inj (atp.symm.trans vp))
  have scope := h.scope
  rw [impl] at scope
  have sameRole : "Container" = a.childName := (Prod.mk.inj (Option.some.inj scope)).2
  have producerShape := h.producerShape
  have sameSeed : "seed" = a.seed := (Receiver.singleton.inj producerShape).1
  have e := (selected_iff _ _ _).mpr h.childElection
  rw [←sameRole,←sameSeed] at e
  have actual : selected (tape mismatchedBody (.child "Container" "seed")) = some 8 := by decide
  have ix : c.child = 8 := Option.some.inj (e.symm.trans actual)
  have cw := h.child
  have actualChild : WrittenImpl mismatchedBody 8 wrongSeedBody := rfl
  rw [ix] at cw
  have eq : a.childImpl = wrongSeedBody :=
    Decl.implementation.inj (Option.some.inj (cw.symm.trans actualChild))
  have body := h.bodyChoice
  rw [eq] at body
  rcases body.2.2 with ⟨w,_⟩ | ⟨w,_,_⟩
  · have impossible := (Prod.mk.inj (Option.some.inj w)).2
    contradiction
  · contradiction

end Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I122.Fixtures
