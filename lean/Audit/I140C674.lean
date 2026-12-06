import Yulang.I140FamilyNameIdentity674

/-! Same authored trees under both decisions. Examples are not a Rust parser
correspondence check. All rejections additionally quantify over all rows. -/
namespace Dots.I140.C674.Checks
open Yulang.Common (Row Occurrence rowLe rowEmpty)
open Dots.I139.C673 (NominalDecl FieldDecl)

def bare (s : String) : Ref := ⟨[],s⟩
def nameIn (s n : String) : Ref := ⟨[s],n⟩
def runField : FieldDecl := ⟨"run",true,.monoUnitBool "'e"⟩
def nominal : NominalDecl := ⟨"Relay",⟨"'e"⟩,[runField]⟩
def later : Receiver := ⟨"accept",bare "Relay",.named "'upper","x",true⟩
def earlier : Receiver := {later with upper := .empty, bodyLiteral := false}
def flip (v : Access := .band) : Family :=
  ⟨"flip",[⟨"coin",v,.monoPureUnitBool⟩,⟨"toss",.band,.monoPureUnitBool⟩]⟩

def branch (s : String) (v : Access := .outside) (opAccess : Access := .band) : Tree :=
  .module s v [.binding .band (.family (flip opAccess))] []

def client (bindings : List Entry) (s : String := "clients") : Tree :=
  .module s .outside bindings [.module "nested" .outside [] []]

def myBoth : List Entry := [.binding .localOnly (.receiver earlier), .binding .localOnly (.receiver later)]
def myFinal : List Entry := [.binding .localOnly (.receiver later)]

def bridge (visibility : Access) (extra : List Entry := []) : Tree :=
  .module "bridge" .outside (.useOne visibility "renamed" (nameIn "left" "flip") :: extra) []

def root (loc : Tree) (type : NominalDecl := nominal) (extras : List Tree := []) : Tree :=
  .module "" .outside [.binding .band (.nominal type)]
    ([loc,branch "left",branch "right",branch "closed" .localOnly,branch "ops" .outside .localOnly] ++ extras)

abbrev relay : Ast :=
  ⟨root (client myBoth),["clients"],[⟨"'arg"⟩,⟨"'upper"⟩,⟨"'unused"⟩],
    ⟨bare "accept",bare "Relay","'arg","run",.perform (nameIn "left" "flip") "coin"⟩⟩

def leftHead : Occurrence := familyHead ["left"] "flip"
def rightHead : Occurrence := familyHead ["right"] "flip"
def first : Positions relay := ⟨0, by decide⟩
def second : Positions relay := ⟨1, by decide⟩
def third : Positions relay := ⟨2, by decide⟩

def rows : Positions relay → Row :=
  fun i x => if i.val = 0 then x = leftHead else if i.val = 1
     then x = leftHead ∨ x = rightHead else True

def selectedLeft : Lowered relay := ⟨first,.named second,some leftHead⟩

theorem baseLower : lower resolve relay = some selectedLeft := by decide

theorem baseDeclared : meaning relay rows := by
  refine ⟨selectedLeft,(lower_exact resolve resolve_exact _ _).mp baseLower,?_,?_⟩
  · intro x hx
    exact Or.inl hx
  · rfl

theorem baseSolutions :
    ∃ scheme ∈ run relay, ∃ p : Positions relay → Row, scheme.instantiate p = rows :=
  (all_rows relay rows).mp baseDeclared

theorem siblingsDifferent : leftHead ≠ rightHead := by
  intro eq
  have paths := (familyHead_path_exact ["left"] ["right"] "flip" "flip").mp eq
  contradiction

theorem covarianceStrict : rowLe (rows first) (rows second) ∧ ¬ rowLe (rows second) (rows first) := by
  constructor
  · intro x hx
    exact Or.inl hx
  · intro reverse
    have rightIn : rows second rightHead := Or.inr rfl
    exact siblingsDifferent (reverse rightHead rightIn).symm

theorem unusedMayContainAll (head : Occurrence) : rows third head := by
  trivial

abbrev bodyOf (a : Ast) (b : WrittenBody) : Ast := {a with call := {a.call with body := b}}
def receiverOf (a : Ast) (r : Ref) : Ast := {a with call := {a.call with receiver := r}}
abbrev entriesOf (a : Ast) (es : List Entry) : Ast := {a with modules := root (client es)}
abbrev fieldsOf (a : Ast) (fs : List FieldDecl) : Ast :=
  {a with modules := root (client myBoth) {nominal with fields := fs}}

theorem siblingOperationSelectsOwnHead :
    checkHead resolve relay (.perform (nameIn "left" "flip") "coin") = some (some leftHead) ∧
    checkHead resolve relay (.perform (nameIn "right" "flip") "coin") = some (some rightHead) := by decide

theorem aliasReexportsSameFamily :
    checkHead resolve {relay with modules := root (client myBoth) nominal [bridge .band]}
      (.perform (nameIn "bridge" "renamed") "coin") = some (some leftHead) := by decide

theorem ancestryIsLexical :
    checkHeader resolve {relay with caller := ["clients","nested"]} = some later ∧
    checkHeader resolve {relay with caller := [], call := {relay.call with receiver := nameIn "clients" "accept"}} = none := by decide

def parentCall (clientName : String) : Ast :=
  { relay with
    caller := []
    call := {relay.call with receiver := nameIn "clients" "accept"}
    modules := root (client [.binding .band (.receiver later)] clientName) }

theorem originalWrittenQualifiedReceiver :
    checkHeader resolve (parentCall "clients") = some later := by decide

theorem sameScopeRebinds (rr : Positions relay → Row) :
    meaning (entriesOf relay myBoth) rr ↔ meaning (entriesOf relay myFinal) rr := by
  have schemes : run (entriesOf relay myBoth) = run (entriesOf relay myFinal) := rfl
  have p := all_rows (entriesOf relay myBoth) rr
  have q := all_rows (entriesOf relay myFinal) rr
  rw [p,q,schemes]

theorem unrelatedFieldKeepsSolutions (rr : Positions relay → Row) :
    meaning relay rr ↔ meaning (fieldsOf relay [runField,{runField with name := "other"}]) rr := by
  have schemes : run relay = run (fieldsOf relay [runField,{runField with name := "other"}]) := rfl
  have p := all_rows relay rr
  have q := all_rows (fieldsOf relay [runField,{runField with name := "other"}]) rr
  rw [p,q,schemes]

theorem invisibleFieldTwinKeepsSolutions :
    run (fieldsOf relay [runField,{runField with visible := false}]) = run relay := rfl

theorem notInTreeDoesNotShadow :
    run { relay with modules := (root (client myBoth) nominal
      [.module "unrelated" .outside [.binding .band (.receiver earlier)] []]) } =
      run relay := rfl

theorem sameFamilyDifferentOperation :
    run (bodyOf relay (.perform (nameIn "left" "flip") "toss")) = run relay := rfl

def dropCaller : Resolver := fun t _ q => resolve t [] q

/-- Mutate only executable lookup. Authored syntax and declarative meaning
are unchanged, but the real local receiver can no longer be found. -/
theorem executableOnlyContrast : meaning relay rows ∧ runWith dropCaller relay = [] :=
  ⟨baseDeclared,rfl⟩

def rejects : List Ast := [
  receiverOf relay (bare "unknown"),
  parentCall "unrelated",
  fieldsOf relay [runField,runField],
  fieldsOf relay [{runField with signature := .monoUnitBool "'wrong"}],
  {relay with call := {relay.call with argumentRow := "'phantom"}},
  entriesOf relay [.binding .localOnly (.receiver {later with upper := .named "'absent"})],
  {relay with rowDeclarations := relay.rowDeclarations ++ [⟨"'unused"⟩]},
  bodyOf relay (.perform (nameIn "left" "flip") "unwritten"),
  bodyOf relay (.perform (nameIn "closed" "flip") "coin"),
  bodyOf relay (.perform (nameIn "ops" "flip") "coin"),
  bodyOf relay (.perform (nameIn "left" "phantom") "coin"),
  bodyOf {relay with modules := (root (client myBoth) nominal
    [.module "wrong" .outside [.binding .band (.family ⟨"flip",[⟨"coin",.band,.other⟩]⟩)] []])}
    (.perform (nameIn "wrong" "flip") "coin"),
  {relay with modules := root (client myBoth) nominal [branch "left"]},
  entriesOf relay [.binding .band (.receiver earlier),.binding .band (.receiver later)],
  entriesOf relay [.binding .outside (.receiver earlier),.binding .outside (.receiver later)],
  bodyOf {relay with modules := root (client myBoth) nominal [bridge .localOnly]}
    (.perform (nameIn "bridge" "renamed") "coin"),
  bodyOf {relay with modules := (root (client myBoth) nominal
    [bridge .outside [.binding .outside (.family {flip with name := "renamed"})]])}
    (.perform (nameIn "bridge" "renamed") "coin"),
  bodyOf {relay with modules := (root (client myBoth) nominal
    [bridge .outside [.useOne .outside "renamed" (nameIn "right" "flip")]])}
    (.perform (nameIn "bridge" "renamed") "coin"),
  { relay with
    call := {relay.call with argumentType := nameIn "other" "Relay"}
    modules := (root (client myBoth) nominal [.module "other" .outside
      [.binding .band (.nominal nominal)] []]) }
]

theorem rejectionChecks : rejects.all (fun a => (run a).isEmpty) = true := by decide

theorem rejectionDeniesAllRows (a : Ast) (ha : a ∈ rejects) (rr : Positions a → Row) :
    run a = [] ∧ ¬ meaning a rr := by
  have hx : run a = [] := List.isEmpty_iff.mp ((List.all_eq_true.mp rejectionChecks) a ha)
  exact ⟨hx,reject_no_solution a hx rr⟩

abbrev pureUpper : Ast := entriesOf relay [.binding .localOnly (.receiver earlier)]
def swappedDeclarations : Ast := entriesOf relay (myBoth.reverse)

theorem emptyUpperEffectImpossible : ∀ rr : Positions pureUpper → Row, ¬ meaning pureUpper rr := by
  intro rr
  apply reject_no_solution pureUpper _ rr
  rfl

theorem changingMyOrderChangesAnswer : run swappedDeclarations = [] := rfl

abbrev literalPure : Ast := bodyOf pureUpper .truth
def literalRows : Positions literalPure → Row := fun i _ => i.val ≠ 0

theorem pureBodyWithUnrestrictedUnusedRows : meaning literalPure literalRows := by
  refine ⟨⟨⟨0,by decide⟩,.empty,none⟩,(lower_exact resolve resolve_exact _ _).mp (by decide),?_,trivial⟩
  intro _ h
  exact False.elim (h rfl)

abbrev sharedBinder : Ast := {relay with call := {relay.call with argumentRow := "'upper"}}

theorem sharedBinderIsOnePosition :
    lower resolve sharedBinder = some ⟨⟨1,by decide⟩,.named ⟨1,by decide⟩,some leftHead⟩ := by decide

theorem noPhantomPosition : ¬ ∃ i : Positions relay, i.val = 3 := by decide

abbrev reorderedBinders : Ast :=
  {relay with rowDeclarations := [⟨"'upper"⟩,⟨"'arg"⟩,⟨"'unused"⟩]}

def transportedRows : Positions reorderedBinders → Row :=
  fun i x => if i.val = 1 then x = leftHead else if i.val = 0
    then x = leftHead ∨ x = rightHead else True

theorem reorderingMovesPositionsWithNames : meaning reorderedBinders transportedRows := by
  refine ⟨⟨⟨1,by decide⟩,.named ⟨0,by decide⟩,some leftHead⟩,
    (lower_exact resolve resolve_exact _ _).mp (by decide),?_,?_⟩
  · intro x hx
    exact Or.inl hx
  · rfl

theorem localAliasWorksOnlyInsideItsModule :
    checkHead resolve
      { relay with caller := ["bridge"]
                   modules := root (client myBoth) nominal [bridge .localOnly] }
      (.perform (bare "renamed") "coin") = some (some leftHead) := by decide

theorem rejectionCount : rejects.length = 19 := rfl

#print axioms Dots.I140.C674.resolve_exact
#print axioms Dots.I140.C674.pathDigits_injective
#print axioms Dots.I140.C674.familyHead_path_exact
#print axioms Dots.I140.C674.all_rows
#print axioms baseDeclared
#print axioms baseSolutions
#print axioms covarianceStrict
#print axioms unusedMayContainAll
#print axioms siblingOperationSelectsOwnHead
#print axioms aliasReexportsSameFamily
#print axioms ancestryIsLexical
#print axioms sameScopeRebinds
#print axioms unrelatedFieldKeepsSolutions
#print axioms executableOnlyContrast
#print axioms rejectionDeniesAllRows
#print axioms emptyUpperEffectImpossible
#print axioms pureBodyWithUnrestrictedUnusedRows
#print axioms sharedBinderIsOnePosition
#print axioms noPhantomPosition
#print axioms reorderingMovesPositionsWithNames
#print axioms localAliasWorksOnlyInsideItsModule
#print axioms rejectionCount

end Dots.I140.C674.Checks
