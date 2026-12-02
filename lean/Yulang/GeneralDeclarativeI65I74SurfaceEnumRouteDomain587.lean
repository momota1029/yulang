import Yulang.GeneralDeclarativeI65I74SurfaceEnumRootRoster587

/-! Determine the ordinary enum router's exact source domain. Failing
this domain is not a language-level rejection or a K2 judgement. -/
namespace Yulang.GeneralDeclarativeI65.I72.SurfaceA1Goal570.S1.S2.S3.NominalWhere579.Snapshot581
namespace EnumRoster586

theorem written_enum_routing_exists_iff_scope_has_unique_method_and_enum_operand
    {f : File} {q : Nat} {c : Call} {t : Tape}
    (sc : SyntaxScope f) (ca : CallAt f q c) (emit : Emit574.emit f q = some t) :
    (∃ out, routeWrittenEnum587 t = some out) ↔
      (∃ root rn, RootRole f c root rn) ∧ (∃ name tag, c.item.value = .variant name tag) := by
  have canonical : t = Emit574.emittedTape f q := Option.some.inj emit.symm
  have ht := canonical.symm ▸ Emit574.executable_tape_has_every_original_field sc ca
  have exactFile := Source576.fileFromTape_exact ht
  obtain ⟨p,st,lp,pref,ls,_⟩ := Lower578.exact_lower_of_source sc ca ht
  constructor
  · rintro ⟨o,run⟩
    cases got : p.call.rootRole with
    | none => simp [routeWrittenEnum587,exactFile,lp,ls,got] at run
    | some pair =>
      obtain ⟨root,rn⟩ := pair
      have unique := (pref.exactOccurrence.uniqueRootRole root rn).mp got
      refine ⟨⟨root,rn,unique⟩,?_⟩
      cases item : p.call.item with
      | earlierReturn i n par a => simp [routeWrittenEnum587,exactFile,lp,ls,got,item] at run
      | writtenEnum i name tag =>
        have loc := pref.exactOccurrence.itemOrigin
        rw [item] at loc
        cases spelling : c.item.value with
        | recCall n a => simp [WrittenItem,spelling] at loc
        | variant n tg => exact ⟨n,tg,rfl⟩
  · rintro ⟨⟨root,rn,role⟩,⟨name,tag,written⟩⟩
    obtain ⟨p,st,out,run,_⟩ := actual_written_enum_routes_exactly sc ca role emit written
    exact ⟨out,run⟩

theorem wrong_source_root_or_operand_cannot_emit_enum_rows
    {f : File} {q : Nat} {c : Call} {t : Tape}
    (sc : SyntaxScope f) (ca : CallAt f q c) (emit : Emit574.emit f q = some t)
    (outside : (∀ root rn, ¬ RootRole f c root rn) ∨
      (∀ name tag, c.item.value ≠ .variant name tag)) :
    routeWrittenEnum587 t = none := by
  cases h : routeWrittenEnum587 t with
  | none => rfl
  | some out =>
    obtain ⟨⟨root,rn,role⟩,⟨name,tag,operand⟩⟩ :=
      (written_enum_routing_exists_iff_scope_has_unique_method_and_enum_operand sc ca emit).mp ⟨out,h⟩
    exact False.elim (outside.elim (fun no => no root rn role) (fun no => no name tag operand))

end EnumRoster586
end Yulang.GeneralDeclarativeI65.I72.SurfaceA1Goal570.S1.S2.S3.NominalWhere579.Snapshot581
