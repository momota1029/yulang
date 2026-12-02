import Yulang.GeneralDeclarativeI65I74SurfaceSolvedWhereExact584

/-! Exact lexical-parent join, independent of whether a parent is
ready or elected. A shared child path is never a candidate identity. -/
namespace Yulang.GeneralDeclarativeI65.I72.SurfaceA1Goal570.S1.S2.RecursivePrincipal582
namespace SolvedWhere583

open S3.NominalWhere579

def probeForParent (probes : List Probe) (ordinal source : Nat) : Option Probe :=
  probes.find? fun b =>
    b.receipt.parent.registryOrdinal == ordinal && b.receipt.parent.source == source

theorem probes_with_the_same_original_parent_ordinal_are_equal
    {f : File} {q : Nat} {c : Call} {a : ValueComponent} {s : Scheme} {b d : Probe}
    (scope : SyntaxScope f) (hb : WrittenProbe f q c a s b) (hd : WrittenProbe f q c a s d)
    (same : b.receipt.parent.registryOrdinal = d.receipt.parent.registryOrdinal) :
    b = d := by
  have orig := original_functional_at_registry_ordinal scope hb.1 hd.1 same
  exact (written_probe_has_exactly_the_original_data hb).trans
    ((congrArg (expectedProbe a) orig).trans (written_probe_has_exactly_the_original_data hd).symm)

theorem probeForParent_exact {f : File} {q : Nat} {c : Call} {a : ValueComponent} {s : Scheme}
    (scope : SyntaxScope f) (probes : List Probe)
    (exactSource : ∀ x ∈ probes, WrittenProbe f q c a s x)
    (ordinal source : Nat) (b : Probe) :
    probeForParent probes ordinal source = some b ↔
      b ∈ probes ∧ b.receipt.parent.registryOrdinal = ordinal ∧ b.receipt.parent.source = source := by
  have get : ∀ {x}, probeForParent probes ordinal source = some x →
      x ∈ probes ∧ x.receipt.parent.registryOrdinal = ordinal ∧ x.receipt.parent.source = source := by
    intro x got
    unfold probeForParent at got
    exact ⟨List.mem_of_find?_eq_some got,by simpa using List.find?_some got⟩
  refine ⟨get,?_⟩
  rintro ⟨mem,atOrdinal,atSource⟩
  cases test : probeForParent probes ordinal source with
  | none =>
    unfold probeForParent at test
    have impossible := List.find?_eq_none.mp test b mem
    simp [atOrdinal,atSource] at impossible
  | some x =>
    obtain ⟨m,i,_⟩ := get test
    have eq := probes_with_the_same_original_parent_ordinal_are_equal scope
      (exactSource x m) (exactSource b mem) (i.trans atOrdinal.symm)
    exact congrArg some eq

end SolvedWhere583
end Yulang.GeneralDeclarativeI65.I72.SurfaceA1Goal570.S1.S2.RecursivePrincipal582
