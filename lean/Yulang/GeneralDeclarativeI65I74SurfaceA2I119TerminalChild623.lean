import Yulang.GeneralDeclarativeI65I74SurfaceA2I119EnumLookup623
import Yulang.GeneralDeclarativeI65I74SurfaceA2I119RosterRole623

namespace Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119

/-- An independent lexical certificate for the existing checker guard.
The body comes from the actual authored implementation occurrence. -/
def AuthoredLiteralTerminal623 (f : File) (i : Nat) (w : Clause) (k : Nat) (n : String) : Prop :=
  ∃ d r tag lit, ImpAt f i d ∧ UniqueRoleAt f d.role r ∧ d.children = [] ∧
    d.method = r.method ∧ r.assoc = some w.outName ∧ r.returns = "str" ∧
    d.body = .string lit ∧ d.output = some (w.outName,.named n) ∧ UniqueEnumAt f n tag k

theorem terminal_child_iff_written_literal623 (f : File) (i : Nat) (w : Clause)
    (k : Nat) (n : String) :
    child f i w = some (k,n) ↔ AuthoredLiteralTerminal623 f i w k n := by
  constructor
  · intro h
    unfold child at h
    cases hi : f[i]? with
    | none => simp [hi] at h
    | some row =>
      cases row <;> simp only [hi,Option.bind_eq_bind,Option.bind_some] at h <;> try contradiction
      case impl d =>
        obtain ⟨r,hr,h⟩ := Option.bind_eq_some_iff.mp h
        have hgate : (!d.children.isEmpty || d.method != r.method ||
            r.assoc != some w.outName || r.returns != "str") = false := by
          cases he : (!d.children.isEmpty || d.method != r.method ||
            r.assoc != some w.outName || r.returns != "str") with
          | false => rfl
          | true => simp [he] at h
        have ⟨⟨⟨empty,method⟩,assoc⟩,returns⟩ :
            (((d.children = []) ∧ d.method = r.method) ∧ r.assoc = some w.outName) ∧ r.returns = "str" := by
          -- Keep the boolean structure outside the remaining match branches.
          simpa [Bool.or_eq_false_iff,Bool.not_eq_false',bne_eq_false_iff_eq,and_assoc] using hgate
        simp only [hgate,Bool.false_eq_true,ite_false] at h
        cases hb : d.body with
        | ctor a t => simp [hb] at h
        | string lit =>
          rw [hb] at h
          cases ho : d.output with
          | none => simp [ho] at h
          | some nv =>
            obtain ⟨name,rhs⟩ := nv
            cases rhs with
            | outVar id => simp [ho] at h
            | named result =>
              simp only [ho] at h
              by_cases eq : name = w.outName
              · simp only [eq,bne_self_eq_false,Bool.false_eq_true,ite_false] at h
                obtain ⟨⟨index,tag⟩,he,hv⟩ := Option.bind_eq_some_iff.mp h
                have pair : (index,result) = (k,n) := Option.some.inj hv
                obtain ⟨rfl,rfl⟩ := Prod.mk.inj pair
                exact ⟨d,r,tag,lit,hi,(role_lookup_matches_authored_position623 f d.role r).mp hr,
                  empty,method,assoc,returns,hb,eq ▸ ho,
                  (enum_lookup_matches_authored_position623 f _ tag _).mp he⟩
              · simp [eq] at h
  · rintro ⟨d,r,tag,lit,hd,hr,hc,hm,ha,ht,hb,ho,he⟩
    unfold ImpAt at hd
    simp [child,hd,(role_lookup_matches_authored_position623 f d.role r).mpr hr,
      hc,hm,ha,ht,hb,ho,(enum_lookup_matches_authored_position623 f n tag k).mpr he]

end Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119
