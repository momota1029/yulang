import Fresh.CaseImage

/-! Print the source of the closed and dynamic comparison fixtures.
    Their only additional argument is named fallback. -/
namespace Fresh.Effect.Branch.CaseTable.Fixture

def part : MessagePart → String
  | .text s => s
  | .payload => "%{x}"
  | .arg i => if i == 0 then "%{fallback}" else "%{unbound}"

def body : Action → String
  | .payload => "x"
  | .arg _ => "fallback"
  | .lit x => display x
  | .abort m => "builtin::abort \"" ++ String.join (m.parts.map part) ++ "\""

def missing : Action := .abort ⟨[.text "index ",.arg 0,.text " is missing"]⟩
def values : Action := .abort ⟨[.arg 0,.text " / ",.payload,.text " / ",.arg 0]⟩

end Fresh.Effect.Branch.CaseTable.Fixture
