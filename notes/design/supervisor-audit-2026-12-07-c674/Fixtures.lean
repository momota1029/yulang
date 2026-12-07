import Yulang.I140FamilyNameIdentity674

/-!
# 独立 AST fixture

宣言位置と行割当てを観測する。各正例で宣言的判断から具体化を取り出し、
任意の返却スキームの具体化を宣言的判断へ戻す。負例は全割当てを排除する。
-/
namespace Dots.I140.C674.SupervisorAudit

open Yulang.Common (Occurrence Row rowLe)
open Dots.I139.C673 (FieldDecl NominalDecl)

/-- An unqualified reference to a written name. -/
def bare (name : String) : Ref := ⟨[], name⟩
/-- A written name qualified by a module path. -/
def qualified (path : Path) (name : String) : Ref := ⟨path, name⟩
/-- The named field whose return row is the nominal formal. -/
def runField : FieldDecl := ⟨"run", true, .monoUnitBool "'effects"⟩
/-- The nominal declaration used as both expected and supplied type. -/
def packet : NominalDecl := ⟨"Packet", ⟨"'effects"⟩, [runField]⟩
/-- An ordinary receiver with a named upper row. -/
def roomy : Receiver := ⟨"accept", bare "Packet", .named "'ceiling", "packet", true⟩
/-- The same receiver with an empty upper row. -/
def pureOnly : Receiver := {roomy with upper := .empty}
/-- An ordinary local receiver binding. -/
def bindMy (r : Receiver) : Entry := .binding .localOnly (.receiver r)
/-- The family spelling shared by the sibling module declarations. -/
def flip : Family := ⟨"flip", [⟨"coin", .band, .monoPureUnitBool⟩]⟩

def coinModule (name : String) (access : Access := .band) : Tree :=
  .module name access [.binding .band (.family flip)] []

/-- A client module with entries in written order. -/
def client (entries : List Entry) (name : String := "clients") : Tree :=
  .module name .band entries []

/-- The fixture root with a nominal declaration and sibling coin families. -/
def moduleTree (clients : Tree) (nominal : NominalDecl := packet)
    (extra : List Tree := []) (entries : List Entry := []) : Tree :=
  .module "" .band (.binding .band (.nominal nominal) :: entries)
    ([clients, coinModule "left", coinModule "right", coinModule "sealed" .localOnly] ++ extra)

/-- The single call and its original row declarations. -/
def fixture (modules : Tree) (caller : Path := ["clients"])
    (receiver : Ref := bare "accept") (family : Ref := qualified ["left"] "flip") : Ast :=
  ⟨modules, caller, [⟨"'payload"⟩, ⟨"'spare"⟩, ⟨"'ceiling"⟩],
    ⟨receiver, bare "Packet", "'payload", "run", .perform family "coin"⟩⟩

/-- The base call selects the left family and the later receiver. -/
def leftCall := fixture (moduleTree (client [bindMy pureOnly, bindMy roomy]))
private def rightCall := fixture leftCall.modules (family := qualified ["right"] "flip")
private def hiddenCall := fixture leftCall.modules (family := qualified ["sealed"] "flip")
private def lastOnly := fixture (moduleTree (client [bindMy roomy]))
private def swapped := fixture (moduleTree (client [bindMy roomy, bindMy pureOnly]))

private def qualifiedReceiver (moduleName : String) : Ast :=
  fixture (moduleTree (client [.binding .band (.receiver roomy)] moduleName))
    [] (qualified ["clients"] "accept")

/-- The declaration position of the flip family in a sibling module. -/
def actSite (moduleName : String) : Located := ⟨[moduleName], 0, .family flip⟩
/-- The effect head of the family in the left module. -/
def leftHead : Occurrence := familyHead ["left"] "flip"
private def rightHead : Occurrence := familyHead ["right"] "flip"

/-- The payload is a singleton, the unused position and upper bound are full. -/
def sampleRows (head : Occurrence) : Fin 3 → Row :=
  fun i occurrence => i.val ≠ 0 ∨ occurrence = head

/-- Some returned scheme instantiates to the supplied original-position assignment. -/
def HasInstance (a : Ast) (rows : Positions a → Row) : Prop :=
  ∃ scheme ∈ run a, ∃ parameters : Positions a → Row, scheme.instantiate parameters = rows

/-- The chosen binder positions are checked before exercising the theorem. -/
theorem accepted (a : Ast) (size : a.rowDeclarations.length = 3)
    (head : Occurrence) (rows : Positions a → Row)
    (lowered : lower resolve a =
      some ⟨⟨0, by omega⟩, .named ⟨2, by omega⟩, some head⟩)
    (payload : rows ⟨0, by omega⟩ head)
    (upper : rowLe (rows ⟨0, by omega⟩) (rows ⟨2, by omega⟩)) :
    ∃ scheme ∈ run a, ∃ parameters : Positions a → Row,
      scheme.instantiate parameters = rows ∧ meaning a (scheme.instantiate parameters) := by
  have decl : meaning a rows := ⟨_, (lower_exact resolve resolve_exact _ _).mp lowered,
    upper, payload⟩
  obtain ⟨s, hs, p, same⟩ := (all_rows a rows).mp decl
  exact ⟨s, hs, p, same, (all_rows a (s.instantiate p)).mpr ⟨s, hs, p, rfl⟩⟩

/-- A rejected AST has neither a declarative assignment nor any instance. -/
theorem rejected (a : Ast) (h : run a = []) (rows : Positions a → Row) :
    ¬ meaning a rows ∧ ¬ HasInstance a rows := by
  refine ⟨reject_no_solution a h rows, ?_⟩
  simp [HasInstance, h]

/-- The written paths resolve to separate declarations with different row heads. -/
theorem siblingSites :
    Resolves leftCall.modules leftCall.caller (qualified ["left"] "flip") (actSite "left") ∧
    Resolves rightCall.modules rightCall.caller (qualified ["right"] "flip") (actSite "right") ∧
    leftHead ≠ rightHead := by
  refine ⟨(resolve_exact _ _ _ _).mp (by decide), (resolve_exact _ _ _ _).mp (by decide), ?_⟩
  intro h
  have paths := (familyHead_path_exact ["left"] ["right"] "flip" "flip").mp h
  exact (by decide : ["left", "flip"] ≠ ["right", "flip"]) paths

/-- The left assignment is recovered from, and validated by, the frozen theorem. -/
theorem leftRoundTrip :
    ∃ scheme ∈ run leftCall, ∃ p : Positions leftCall → Row,
      scheme.instantiate p = sampleRows leftHead ∧ meaning leftCall (scheme.instantiate p) :=
  accepted leftCall rfl leftHead (sampleRows leftHead) (by decide) (Or.inr rfl)
    (fun _ _ => Or.inl (by decide))

/-- The right assignment is recovered from, and validated by, the frozen theorem. -/
theorem rightRoundTrip :
    ∃ scheme ∈ run rightCall, ∃ p : Positions rightCall → Row,
      scheme.instantiate p = sampleRows rightHead ∧ meaning rightCall (scheme.instantiate p) :=
  accepted rightCall rfl rightHead (sampleRows rightHead) (by decide) (Or.inr rfl)
    (fun _ _ => Or.inl (by decide))

/-- The right call rejects the assignment containing only the left payload head. -/
theorem rightCannotUseLeftRows :
    ¬ meaning rightCall (sampleRows leftHead) ∧ ¬ HasInstance rightCall (sampleRows leftHead) := by
  have wrong : ¬ meaning rightCall (sampleRows leftHead) := by
    rintro ⟨site, declares, _, effect⟩
    have actual : lower resolve rightCall =
        some ⟨⟨0, by decide⟩, .named ⟨2, by decide⟩, some rightHead⟩ := by decide
    have fixed := (lower_exact resolve resolve_exact _ _).mpr declares
    rw [actual] at fixed
    cases Option.some.inj fixed
    change (0 : Nat) ≠ 0 ∨ rightHead = leftHead at effect
    exact effect.elim (fun h => h rfl) (fun h => siblingSites.2.2 h.symm)
  exact ⟨wrong, fun h => wrong ((all_rows rightCall _).mpr h)⟩

/-- The written path through the hidden module has no solution. -/
theorem hiddenRejected (rows : Positions hiddenCall → Row) :
    run hiddenCall = [] ∧ ¬ meaning hiddenCall rows ∧ ¬ HasInstance hiddenCall rows :=
  ⟨rfl, rejected hiddenCall rfl rows⟩

/-- The original clients qualifier resolves and admits the assignment. -/
theorem qualifiedBeforeRename :
    ∃ scheme ∈ run (qualifiedReceiver "clients"), ∃ p : Positions (qualifiedReceiver "clients") → Row,
      scheme.instantiate p = sampleRows leftHead ∧
      meaning (qualifiedReceiver "clients") (scheme.instantiate p) :=
  accepted (qualifiedReceiver "clients") rfl leftHead (sampleRows leftHead) (by decide)
    (Or.inr rfl) (fun _ _ => Or.inl (by decide))

/-- Renaming clients while retaining the reference rules out every assignment. -/
theorem renamedRejected (rows : Positions (qualifiedReceiver "unrelated") → Row) :
    run (qualifiedReceiver "unrelated") = [] ∧ ¬ meaning (qualifiedReceiver "unrelated") rows ∧
    ¬ HasInstance (qualifiedReceiver "unrelated") rows :=
  ⟨rfl, rejected (qualifiedReceiver "unrelated") rfl rows⟩

/-- The later my declaration is selected by its authored position. -/
theorem laterBindingSite :
    Resolves leftCall.modules leftCall.caller leftCall.call.receiver
      ⟨["clients"], 1, .receiver roomy⟩ :=
  (resolve_exact _ _ _ _).mp (by decide)

/-- Dropping the earlier my binding preserves both sides for every assignment. -/
theorem laterWinsForAllRows (rows : Fin 3 → Row) :
    run leftCall = run lastOnly ∧ (meaning leftCall rows ↔ meaning lastOnly rows) := by
  refine ⟨rfl, ?_⟩
  rw [all_rows leftCall rows, all_rows lastOnly rows]
  rfl

/-- Reversing the written order selects the empty upper bound and rules out every assignment. -/
theorem swappingSelectsEmpty (rows : Positions swapped → Row) :
    Resolves swapped.modules swapped.caller swapped.call.receiver
      ⟨["clients"], 1, .receiver pureOnly⟩ ∧
    run swapped = [] ∧ ¬ meaning swapped rows ∧ ¬ HasInstance swapped rows :=
  ⟨(resolve_exact _ _ _ _).mp (by decide), rfl, rejected swapped rfl rows⟩

#print axioms leftRoundTrip
#print axioms rightRoundTrip
#print axioms rightCannotUseLeftRows
#print axioms hiddenRejected
#print axioms qualifiedBeforeRename
#print axioms renamedRejected
#print axioms laterWinsForAllRows
#print axioms swappingSelectsEmpty

end Dots.I140.C674.SupervisorAudit
