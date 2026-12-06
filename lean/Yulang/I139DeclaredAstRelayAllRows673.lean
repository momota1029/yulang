import Yulang.CommonRowHeadSolver

namespace Dots.I139.C673
open Yulang
open Common (Row Occurrence rowLe rowEmpty)
open CommonRowHeadFlow (Problem Scheme Models)
open RowFlowSchemes (FlatConstraint FlatModels)

/- Single lexical row scope, named receiver signature, nonrecursive nominal
   with one declared row formal, and the selected field returning that row.
   Family symbols are stable authored name tokens, not occurrence slots.
   Module visibility below is trusted declaration data, not name resolution. -/

inductive UpperSyntax where
  | named (binder : String)
  | empty
  deriving DecidableEq

inductive Body where
  | truth
  | perform (family : Nat) (operation : String)
  deriving DecidableEq

inductive FieldType where
  | monoUnitBool (returnFormal : String)
  | other
  deriving DecidableEq

inductive OpType where
  | monoPureUnitBool
  | other
  deriving DecidableEq

structure ReceiverDecl where
  name : String
  parameterNominal : String
  parameterRow : UpperSyntax
  deriving DecidableEq

structure FieldDecl where
  name : String
  visible : Bool
  signature : FieldType
  deriving DecidableEq

structure RowBinderDecl where
  name : String
  deriving DecidableEq

structure NominalDecl where
  name : String
  formal : RowBinderDecl
  fields : List FieldDecl
  deriving DecidableEq

structure OperationDecl where
  name : String
  visible : Bool
  signature : OpType
  deriving DecidableEq

structure FamilyDecl where
  symbol : Nat
  operations : List OperationDecl
  deriving DecidableEq

inductive Decl where
  | receiver (d : ReceiverDecl)
  | nominal (d : NominalDecl)
  | family (d : FamilyDecl)
  deriving DecidableEq

/-- Module contents form a tree: 'beside' groups sibling items without adding
a module scope. Neither a chosen declaration nor a row position is stored. -/
inductive ModuleTree where
  | empty
  | leaf (visible : Bool) (decl : Decl)
  | moduleNode (name : String) (visible : Bool) (contents : ModuleTree)
  | beside (left right : ModuleTree)
  deriving DecidableEq

def visibleDecls : ModuleTree → List Decl
  | .empty => []
  | .leaf true d => [d]
  | .leaf false _ => []
  | .moduleNode _ true t => visibleDecls t
  | .moduleNode _ false _ => []
  | .beside l r => visibleDecls l ++ visibleDecls r

structure Application where
  nominal : String
  row : String
  body : Body
  deriving DecidableEq

structure Call where
  receiverName : String
  fieldName : String
  argument : Application
  deriving DecidableEq

structure Ast where
  modules : ModuleTree
  /-- Ordered original syntactic row binder declarations of the lexical scope.
  Only this constructor introduces positions, and references just name them. -/
  rowDeclarations : List RowBinderDecl
  call : Call
  deriving DecidableEq

abbrev Positions (a : Ast) := Fin a.rowDeclarations.length

def nameAt (a : Ast) (i : Positions a) : String := (a.rowDeclarations[i]).name

def receivers (a : Ast) : List ReceiverDecl :=
  (visibleDecls a.modules).filterMap fun
    | .receiver d => some d
    | _ => none

def nominals (a : Ast) : List NominalDecl :=
  (visibleDecls a.modules).filterMap fun
    | .nominal d => some d
    | _ => none

def families (a : Ast) : List FamilyDecl :=
  (visibleDecls a.modules).filterMap fun
    | .family d => some d
    | _ => none

def receiverMatches (a : Ast) : List ReceiverDecl :=
  (receivers a).filter (fun d => decide (d.name = a.call.receiverName))

def nominalMatches (a : Ast) (name : String) : List NominalDecl :=
  (nominals a).filter (fun d => decide (d.name = name))

def fieldMatches (n : NominalDecl) (name : String) : List FieldDecl :=
  n.fields.filter (fun d => decide (d.visible = true ∧ d.name = name))

def familyMatches (a : Ast) (symbol : Nat) : List FamilyDecl :=
  (families a).filter (fun d => decide (d.symbol = symbol))

def operationMatches (f : FamilyDecl) (name : String) : List OperationDecl :=
  f.operations.filter (fun d => decide (d.visible = true ∧ d.name = name))

def binderMatches (a : Ast) (name : String) : List (Positions a) :=
  (List.finRange a.rowDeclarations.length).filter (fun i => decide (nameAt a i = name))

/-- Syntax-directed, multiplicity-sensitive statement of a unique declaration.
The head rule selects its occurrence only when no subsequent declaration
matches. The skip rule may pass only a declaration that does not match. -/
inductive UniqueHit (p : α → Prop) : List α → α → Prop where
  | head {v : α} {xs : List α} :
      p v → (∀ x ∈ xs, ¬ p x) → UniqueHit p (v :: xs) v
  | skip {head v : α} {xs : List α} :
      ¬ p head → UniqueHit p xs v → UniqueHit p (head :: xs) v

theorem hit_exact (xs : List α) (p : α → Prop) [DecidablePred p] (v : α) :
    xs.filter (fun x => decide (p x)) = [v] ↔ UniqueHit p xs v := by
  induction xs with
  | nil =>
    constructor
    · simp
    · intro h; cases h
  | cons x xs ih =>
    by_cases yes : p x
    · simp only [List.filter_cons, yes, decide_true, ite_true, List.cons.injEq]
      constructor
      · rintro ⟨rfl, h⟩
        exact .head yes (by simpa using (List.filter_eq_nil_iff.mp h))
      · intro h
        cases h with
        | head good tail =>
          exact ⟨rfl, List.filter_eq_nil_iff.mpr (by simpa using tail)⟩
        | skip no tail => exact False.elim (no yes)
    · simp only [List.filter_cons, yes, decide_false, Bool.false_eq_true, ite_false, ih]
      constructor
      · exact .skip yes
      · intro h
        cases h with
        | head good tail => exact False.elim (yes good)
        | skip no tail => exact tail

def Binds (a : Ast) (name : String) (i : Positions a) : Prop :=
  UniqueHit (fun k => nameAt a k = name) (List.finRange a.rowDeclarations.length) i

@[simp] theorem receiver_hit (a : Ast) (r : ReceiverDecl) :
    receiverMatches a = [r] ↔ UniqueHit (fun d => d.name = a.call.receiverName) (receivers a) r :=
  hit_exact _ _ _

@[simp] theorem nominal_hit (a : Ast) (name : String) (n : NominalDecl) :
    nominalMatches a name = [n] ↔ UniqueHit (fun d => d.name = name) (nominals a) n :=
  hit_exact _ _ _

@[simp] theorem field_hit (n : NominalDecl) (name : String) (f : FieldDecl) :
    fieldMatches n name = [f] ↔ UniqueHit (fun d => d.visible = true ∧ d.name = name) n.fields f :=
  hit_exact _ _ _

@[simp] theorem family_hit (a : Ast) (sym : Nat) (f : FamilyDecl) :
    familyMatches a sym = [f] ↔ UniqueHit (fun d => d.symbol = sym) (families a) f :=
  hit_exact _ _ _

@[simp] theorem operation_hit (f : FamilyDecl) (name : String) (o : OperationDecl) :
    operationMatches f name = [o] ↔
      UniqueHit (fun d => d.visible = true ∧ d.name = name) f.operations o :=
  hit_exact _ _ _

@[simp] theorem binder_hit (a : Ast) (name : String) (i : Positions a) :
    binderMatches a name = [i] ↔ Binds a name i :=
  hit_exact _ _ _

def pick : List α → Option α
  | [x] => some x
  | _ => none

@[simp] theorem pick_eq_some {xs : List α} {x : α} :
    pick xs = some x ↔ xs = [x] := by
  cases xs with
  | nil => simp [pick]
  | cons x xs => cases xs <;> simp [pick]

def headerCheck (a : Ast) : Option ReceiverDecl := do
  let r ← pick (receiverMatches a)
  if r.parameterNominal ≠ a.call.argument.nominal then none else
    let n ← pick (nominalMatches a r.parameterNominal)
    let f ← pick (fieldMatches n a.call.fieldName)
    if f.signature = .monoUnitBool n.formal.name then some r else none

def Header (a : Ast) (r : ReceiverDecl) : Prop :=
  UniqueHit (fun d => d.name = a.call.receiverName) (receivers a) r ∧
    r.parameterNominal = a.call.argument.nominal ∧
    ∃ n f, UniqueHit (fun d => d.name = r.parameterNominal) (nominals a) n ∧
      UniqueHit (fun d => d.visible = true ∧ d.name = a.call.fieldName) n.fields f ∧
      f.signature = .monoUnitBool n.formal.name

theorem header_exact (a : Ast) (r : ReceiverDecl) :
    headerCheck a = some r ↔ Header a r := by
  classical
  simp [headerCheck, Header, Option.bind_eq_some_iff]
  constructor
  · rintro ⟨r', hr, he, n, hn, f, hf, hs, rfl⟩
    exact ⟨hr,he,n,hn,f,hf,hs⟩
  · rintro ⟨hr,he,n,hn,f,hf,hs⟩
    exact ⟨r,hr,he,n,hn,f,hf,hs,rfl⟩

inductive Upper (a : Ast) where
  | named (position : Positions a)
  | empty
  deriving DecidableEq

def upperCheck (a : Ast) : UpperSyntax → Option (Upper a)
  | .named s => (pick (binderMatches a s)).map Upper.named
  | .empty => some Upper.empty

def UpperDeclared (a : Ast) : UpperSyntax → Upper a → Prop
  | .named s, .named i => Binds a s i
  | .empty, .empty => True
  | _, _ => False

theorem upper_exact (a : Ast) (s : UpperSyntax) (p : Upper a) :
    upperCheck a s = some p ↔ UpperDeclared a s p := by
  cases s <;> cases p <;> simp [upperCheck, UpperDeclared, Option.map_eq_some_iff]

def headCheck (a : Ast) : Body → Option (Option Occurrence)
  | .truth => some none
  | .perform sym name => do
    let f ← pick (familyMatches a sym)
    let o ← pick (operationMatches f name)
    if o.signature = .monoPureUnitBool then some (some (f.symbol,[])) else none

def HeadDeclared (a : Ast) : Body → Option Occurrence → Prop
  | .truth, h => h = none
  | .perform sym name, h =>
    ∃ f o, UniqueHit (fun d => d.symbol = sym) (families a) f ∧
      UniqueHit (fun d => d.visible = true ∧ d.name = name) f.operations o ∧
      o.signature = .monoPureUnitBool ∧ h = some (f.symbol,[])

theorem head_exact (a : Ast) (body : Body) (h : Option Occurrence) :
    headCheck a body = some h ↔ HeadDeclared a body h := by
  classical
  cases body <;> simp [headCheck, HeadDeclared, Option.bind_eq_some_iff] <;> grind

structure Resolved (a : Ast) where
  argument : Positions a
  upper : Upper a
  effect : Option Occurrence
  deriving DecidableEq

def lower (a : Ast) : Option (Resolved a) := do
  if ¬ (a.rowDeclarations.map RowBinderDecl.name).Nodup then none else
    let r ← headerCheck a
    let i ← pick (binderMatches a a.call.argument.row)
    let u ← upperCheck a r.parameterRow
    let h ← headCheck a a.call.argument.body
    pure ⟨i,u,h⟩

def ResolvedAt (a : Ast) (d : Resolved a) : Prop :=
  (a.rowDeclarations.map RowBinderDecl.name).Nodup ∧
  ∃ r, Header a r ∧ Binds a a.call.argument.row d.argument ∧
    UpperDeclared a r.parameterRow d.upper ∧
    HeadDeclared a a.call.argument.body d.effect

theorem lower_exact (a : Ast) (d : Resolved a) :
    lower a = some d ↔ ResolvedAt a d := by
  classical
  obtain ⟨i,u,h⟩ := d
  simp [lower, ResolvedAt, Option.bind_eq_some_iff, header_exact, Binds,
    upper_exact, head_exact, and_assoc, and_left_comm, and_comm]

def UpperHolds (rows : Positions a → Row) (i : Positions a) : Upper a → Prop
  | .named k => rowLe (rows i) (rows k)
  | .empty => rowLe (rows i) rowEmpty

def EffectHolds (row : Row) : Option Occurrence → Prop
  | none => True
  | some h => row h

/-- Declarative meaning: syntax-only unique declaration judgments, then
row membership and inclusion on original occurrences. No lowering or solver. -/
def meaning (a : Ast) (rows : Positions a → Row) : Prop :=
  ∃ d : Resolved a, ResolvedAt a d ∧ UpperHolds rows d.argument d.upper ∧
    EffectHolds (rows d.argument) d.effect

def generate (d : Resolved a) : Problem a.rowDeclarations.length :=
  let flow : FlatConstraint _ :=
    match d.upper with
    | .named k => .flow d.argument k
    | .empty => .pure d.argument
  ⟨[flow],d.effect.toList.map (fun h => (d.argument,h))⟩

def run (a : Ast) : List (Scheme a.rowDeclarations.length) :=
  (lower a).elim [] (fun d => CommonRowHeadSolver.solve (generate d))

/-- All source positions are positions of original row binder declarations.
The output equals any and only the declarative unrestricted assignment on
this entire original domain, including its unreferenced declarations. -/
def ScopedDeclaredAstRelayAllRowsI139C673 : Prop :=
  ∀ (a : Ast) (rows : Positions a → Row), meaning a rows ↔
    ∃ scheme ∈ run a, ∃ parameters : Positions a → Row, scheme.instantiate parameters = rows

theorem generated_exact (d : Resolved a) (rows : Positions a → Row) :
    Models (generate d) rows ↔
      UpperHolds rows d.argument d.upper ∧ EffectHolds (rows d.argument) d.effect := by
  obtain ⟨i,u,h⟩ := d
  cases u <;> cases h <;>
    simp [generate,Models,UpperHolds,EffectHolds,FlatModels,FlatConstraint.Holds,
      Common.rowAlgebra]

theorem all_rows : ScopedDeclaredAstRelayAllRowsI139C673 := by
  intro a rows
  cases l : lower a with
  | none =>
    simp [meaning, ← lower_exact, l, run]
  | some d =>
    simp only [meaning, ← lower_exact, l, Option.some.injEq, exists_eq_left', run,
      Option.elim_some]
    rw [← CommonRowHeadSolver.solve_all_instances_exact]
    exact (generated_exact d rows).symm

theorem source_binder_name (a : Ast) (s : String) (i : Positions a) :
    Binds a s i → nameAt a i = s := by
  intro h
  have hin : i ∈ binderMatches a s := by rw [(binder_hit _ _ _).mpr h]; simp
  exact of_decide_eq_true (List.mem_filter.mp hin).2

theorem same_binder_same_position (a : Ast) (s : String) (i j : Positions a) :
    Binds a s i → Binds a s j → i = j := by
  intro hi hj
  exact List.cons.inj (((binder_hit _ _ _).mpr hi).symm.trans ((binder_hit _ _ _).mpr hj)) |>.1

theorem source_domain_cardinality (a : Ast) :
    (List.finRange a.rowDeclarations.length).length = a.rowDeclarations.length := by
  simp


/-- Source declaration membership under visibility is independent of lookups. -/
inductive VisibleAt (d : Decl) : ModuleTree → Prop where
  | leaf : VisibleAt d (.leaf true d)
  | enter {name t} : VisibleAt d t → VisibleAt d (.moduleNode name true t)
  | left {l r} : VisibleAt d l → VisibleAt d (.beside l r)
  | right {l r} : VisibleAt d r → VisibleAt d (.beside l r)

theorem visible_exact (tree : ModuleTree) (d : Decl) :
    d ∈ visibleDecls tree ↔ VisibleAt d tree := by
  induction tree with
  | empty =>
    constructor
    · simp [visibleDecls]
    · intro h; cases h
  | leaf vis d' =>
    cases vis with
    | false =>
      constructor
      · simp [visibleDecls]
      · intro h; cases h
    | true =>
      constructor
      · intro h
        have e : d = d' := by simpa [visibleDecls] using h
        subst d'
        exact .leaf
      · intro h; cases h; simp [visibleDecls]
  | moduleNode name vis t ih =>
    cases vis with
    | false =>
      constructor
      · simp [visibleDecls]
      · intro h; cases h
    | true =>
      constructor
      · exact fun h => .enter (ih.mp h)
      · intro h; cases h with | enter h => exact ih.mpr h
  | beside l r ihl ihr =>
    simp only [visibleDecls,List.mem_append,ihl,ihr]
    constructor
    · rintro (h|h)
      · exact .left h
      · exact .right h
    · intro h
      cases h with
      | left h => exact .inl h
      | right h => exact .inr h


theorem unique_hit_origin {p : α → Prop} {xs : List α} {d : α}
    (h : UniqueHit p xs d) : p d ∧ d ∈ xs := by
  induction h with
  | head good _ => exact ⟨good,List.mem_cons_self⟩
  | skip _ _ ih => exact ⟨ih.1,List.mem_cons_of_mem _ ih.2⟩

theorem receiver_is_from_tree (a : Ast) (r : ReceiverDecl) (h : Header a r) :
    VisibleAt (.receiver r) a.modules ∧ r.name = a.call.receiverName := by
  have raw := unique_hit_origin h.1
  obtain ⟨d,hm,h₁⟩ := List.mem_filterMap.mp raw.2
  cases d <;> simp_all
  exact (visible_exact _ _).mp hm

theorem nominal_is_from_tree (a : Ast) (n : NominalDecl) (name : String)
    (h : UniqueHit (fun d => d.name = name) (nominals a) n) :
    VisibleAt (.nominal n) a.modules ∧ n.name = name := by
  have raw := unique_hit_origin h
  obtain ⟨d,hm,h₁⟩ := List.mem_filterMap.mp raw.2
  cases d <;> simp_all
  exact (visible_exact _ _).mp hm

theorem family_is_from_tree (a : Ast) (f : FamilyDecl) (sym : Nat)
    (h : UniqueHit (fun d => d.symbol = sym) (families a) f) :
    VisibleAt (.family f) a.modules ∧ f.symbol = sym := by
  have raw := unique_hit_origin h
  obtain ⟨d,hm,h₁⟩ := List.mem_filterMap.mp raw.2
  cases d <;> simp_all
  exact (visible_exact _ _).mp hm

theorem selected_header_field (a : Ast) (r : ReceiverDecl) (h : Header a r) :
    ∃ n f, VisibleAt (.nominal n) a.modules ∧ n.name = r.parameterNominal ∧
      f ∈ n.fields ∧ f.visible = true ∧ f.name = a.call.fieldName ∧
      f.signature = .monoUnitBool n.formal.name := by
  obtain ⟨_, _, n, f, hn, hf, hs⟩ := h
  have nh := nominal_is_from_tree a n _ hn
  have fh := unique_hit_origin hf
  exact ⟨n,f,nh.1,nh.2,fh.2,fh.1.1,fh.1.2,hs⟩

theorem selected_operation_is_written (a : Ast) (sym : Nat) (name : String)
    (h : Option Occurrence) (seen : HeadDeclared a (.perform sym name) h) :
    ∃ f o, VisibleAt (.family f) a.modules ∧ f.symbol = sym ∧
      o ∈ f.operations ∧ o.visible = true ∧ o.name = name ∧
      o.signature = .monoPureUnitBool ∧ h = some (sym,[]) := by
  obtain ⟨f,o,hf,ho,hs,hh⟩ := seen
  have fo := family_is_from_tree a f sym hf
  have oo := unique_hit_origin ho
  exact ⟨f,o,fo.1,fo.2,oo.2,oo.1.1,oo.1.2,hs,by simpa [fo.2] using hh⟩

theorem original_declaration (a : Ast) (i : Positions a) :
    a.rowDeclarations[i.val]? = some a.rowDeclarations[i] :=
  List.getElem?_eq_getElem i.isLt

theorem no_extra_position (a : Ast) :
    ¬ ∃ i : Positions a, i.val = a.rowDeclarations.length := by
  rintro ⟨i,hi⟩
  exact (Nat.ne_of_lt i.isLt) hi

namespace Fixture

def runField : FieldDecl := ⟨"run",true,.monoUnitBool "'e"⟩

def box (fields : List FieldDecl) : NominalDecl :=
  ⟨"Relay",⟨"'e"⟩,fields⟩

def coin : OperationDecl := ⟨"coin",true,.monoPureUnitBool⟩

def core (expected : UpperSyntax) (fields : List FieldDecl)
    (operations : List OperationDecl) : ModuleTree :=
  .beside
    (.moduleNode "use" true (.leaf true (.receiver ⟨"receive","Relay",expected⟩)))
    (.moduleNode "definitions" true
      (.beside (.leaf true (.nominal (box fields)))
        (.moduleNode "effects" true (.leaf true (.family ⟨7,operations⟩)))))

def relay : Ast :=
  ⟨core (.named "'b") [runField] [coin], [⟨"'a"⟩,⟨"'b"⟩,⟨"'unused"⟩],
    ⟨"receive","run",⟨"Relay","'a",.perform 7 "coin"⟩⟩⟩

def p0 : Fin 3 := 0
def p1 : Fin 3 := 1
def p2 : Fin 3 := 2

def declared : Resolved relay := ⟨p0,.named p1,some (7,[])⟩

def rows : Positions relay → Row := fun i atom =>
  if i.val = 0 then atom = (7,[]) else True

theorem lowered_original_positions : lower relay = some declared := by decide

theorem resolved_declared_positions : ResolvedAt relay declared :=
  (lower_exact _ _).mp lowered_original_positions

theorem receiver_origin :
    VisibleAt (.receiver ⟨"receive","Relay",.named "'b"⟩) relay.modules :=
  .left (.enter .leaf)

theorem baseline_satisfies_declaration : meaning relay rows := by
  refine ⟨declared,resolved_declared_positions,?_,?_⟩
  · change rowLe (rows p0) (rows p1)
    intro atom _
    simp [rows,p1]
  · change rows p0 (7,[])
    simp [rows,p0]

theorem baseline_from_fixed_theorem :
    ∃ s ∈ run relay, ∃ p : Positions relay → Row, s.instantiate p = rows :=
  (all_rows relay rows).mp baseline_satisfies_declaration

theorem strict_containment : ¬ rowLe (rows p1) (rows p0) := by
  intro h
  have r := h (8,[]) (by simp [rows,p1])
  simp [rows,p0] at r

theorem unused_row_can_have_arbitrary_support : ∀ atom : Occurrence, rows p2 atom := by
  intro atom; simp [rows,p2]

def missingReceiver : Ast :=
  {relay with call := {relay.call with receiverName := "notDeclared"}}

theorem reject_unknown_receiver : run missingReceiver = [] := by decide

def invisibleReceiver : Ast :=
  {relay with modules :=
    (.beside (.moduleNode "closed" false
      (.moduleNode "otherwiseVisible" true (.leaf true (.receiver ⟨"receive","Relay",.named "'b"⟩))))
      (.moduleNode "definitions" true
        (.beside (.leaf true (.nominal (box [runField])))
          (.leaf true (.family ⟨7,[coin]⟩)))))}

theorem reject_receiver_under_invisible_ancestor : run invisibleReceiver = [] := by decide

def duplicateField : Ast :=
  {relay with modules := core (.named "'b") [runField,runField] [coin]}

theorem reject_duplicate_visible_field : run duplicateField = [] := by decide

def extraField : Ast :=
  {relay with modules := core (.named "'b") [⟨"inspect",true,.other⟩,runField] [coin]}

theorem unrelated_field_keeps_selection :
    fieldMatches (box [⟨"inspect",true,.other⟩,runField]) "run" = [runField] := by decide

theorem unrelated_field_keeps_schemes : run extraField = run relay := by rfl

theorem unrelated_field_keeps_all_original_meanings (r : Positions relay → Row) :
    meaning extraField r ↔ meaning relay r := by
  calc
    meaning extraField r ↔
        (∃ s ∈ run extraField, ∃ p : Positions relay → Row, s.instantiate p = r) :=
      all_rows extraField r
    _ ↔ (∃ s ∈ run relay, ∃ p : Positions relay → Row, s.instantiate p = r) := by
      exact Iff.rfl
    _ ↔ meaning relay r := (all_rows relay r).symm

def shadowHiddenField : Ast :=
  {relay with modules := core (.named "'b") [{runField with visible := false},runField] [coin]}

theorem hidden_same_name_field_keeps_schemes : run shadowHiddenField = run relay := by rfl

def mismatchedFormal : Ast :=
  {relay with modules := core (.named "'b") [{runField with signature := .monoUnitBool "'other"}] [coin]}

theorem reject_nonmatching_row_formal : run mismatchedFormal = [] := by decide

def useGhost : Ast :=
  {relay with call := {relay.call with argument := {relay.call.argument with row := "'ghost"}}}

theorem reject_undeclared_binder : run useGhost = [] := by decide

theorem phantom_fourth_position_impossible : ¬ ∃ i : Positions relay, i.val = 3 :=
  no_extra_position relay

def duplicatesInScope : Ast :=
  {relay with rowDeclarations := [⟨"'a"⟩,⟨"'b"⟩,⟨"'a"⟩]}

theorem reject_duplicate_binder_name : run duplicatesInScope = [] := by decide

def sameName : Ast :=
  {relay with modules := core (.named "'a") [runField] [coin]}

theorem same_name_lowers_to_same_position :
    lower sameName = some ⟨p0,.named p0,some (7,[])⟩ := by decide

def reordered : Ast :=
  {relay with rowDeclarations := [⟨"'b"⟩,⟨"'a"⟩,⟨"'unused"⟩]}

theorem follows_binder_declaration_order :
    lower reordered = some ⟨p1,.named p0,some (7,[])⟩ := by decide

def pureExpected : Ast :=
  {relay with modules := core .empty [runField] [coin]}

theorem explicit_pure_expected_conflicts : run pureExpected = [] := by decide

def unknownOp : Ast :=
  {relay with call := {relay.call with argument := {relay.call.argument with body := .perform 7 "missing"}}}

theorem reject_unwritten_operation : run unknownOp = [] := by decide

def hiddenOp : Ast :=
  {relay with modules := core (.named "'b") [runField] [{coin with visible := false}]}

theorem reject_invisible_operation : run hiddenOp = [] := by decide

def wrongOpType : Ast :=
  {relay with modules := core (.named "'b") [runField] [{coin with signature := .other}]}

theorem reject_operation_outside_mono_signature : run wrongOpType = [] := by decide

def unusedSameFamilyOp : Ast :=
  {relay with modules := core (.named "'b") [runField] [⟨"peek",true,.monoPureUnitBool⟩,coin]}

theorem same_family_other_operation_keeps_schemes : run unusedSameFamilyOp = run relay := by rfl

def pureBody (a : Ast) : Ast :=
  {a with call := {a.call with argument := {a.call.argument with body := .truth}}}

theorem literal_body_can_obey_pure_return : (run (pureBody pureExpected)).isEmpty = false := by decide

theorem pure_body_does_not_default_unused_binder (atom : Occurrence) :
    ∃ s ∈ run (pureBody relay), ∃ p : Positions relay → Row, s.instantiate p p2 atom := by
  have hm : meaning (pureBody relay) rows := by
    refine ⟨⟨p0,.named p1,none⟩,(lower_exact _ _).mp (by decide),?_,trivial⟩
    change rowLe (rows p0) (rows p1)
    intro h _
    simp [rows,p1]
  obtain ⟨s, hs, p, eqr⟩ := (all_rows (pureBody relay) rows).mp hm
  exact ⟨s,hs,p,by rw [eqr]; exact unused_row_can_have_arbitrary_support atom⟩

def unrelatedDeclaration : Ast :=
  {relay with modules := (.beside
    (.moduleNode "noise" true (.leaf true (.receiver ⟨"unrelated","nowhere",.empty⟩)))
    relay.modules)}

theorem unrelated_declaration_keeps_schemes : run unrelatedDeclaration = run relay := by rfl


theorem relay_meaning_exact (r : Positions relay → Row) :
    meaning relay r ↔ rowLe (r p0) (r p1) ∧ r p0 (7,[]) := by
  simp [meaning, ← lower_exact, lowered_original_positions, declared, UpperHolds, EffectHolds]

def backwards : Positions relay → Row := fun i atom =>
  if i.val = 0 then True else atom = (7,[])

theorem reverse_only_is_not_returned :
    rowLe (backwards p1) (backwards p0) ∧
    ¬ ∃ s ∈ run relay, ∃ p : Positions relay → Row, s.instantiate p = backwards := by
  refine ⟨by simp [backwards,p0,rowLe],?_⟩
  intro hs
  have sem := (relay_meaning_exact backwards).mp ((all_rows relay backwards).mpr hs)
  have bad := sem.1 (8,[]) (by simp [backwards,p0])
  simp [backwards,p1] at bad

theorem reorder_meaning_exact (r : Positions reordered → Row) :
    meaning reordered r ↔ rowLe (r p1) (r p0) ∧ r p1 (7,[]) := by
  simp [meaning, ← lower_exact, follows_binder_declaration_order, UpperHolds, EffectHolds]

def renamePositions (r : Positions relay → Row) : Positions reordered → Row :=
  fun i => if i.val = 0 then r p1 else if i.val = 1 then r p0 else r p2

theorem reorder_transports_meaning (r : Positions relay → Row) :
    meaning reordered (renamePositions r) ↔ meaning relay r := by
  rw [reorder_meaning_exact,relay_meaning_exact]
  simp [renamePositions,p0,p1]

theorem reorder_transports_all_instances (r : Positions relay → Row) :
    (∃ s ∈ run reordered, ∃ p : Positions reordered → Row, s.instantiate p = renamePositions r) ↔
    (∃ s ∈ run relay, ∃ p : Positions relay → Row, s.instantiate p = r) :=
  ((all_rows reordered (renamePositions r)).symm.trans (reorder_transports_meaning r)).trans
    (all_rows relay r)

end Fixture

#print axioms Fixture.relay_meaning_exact
#print axioms Fixture.reverse_only_is_not_returned
#print axioms Fixture.reorder_transports_meaning
#print axioms Fixture.reorder_transports_all_instances
#print axioms hit_exact
#print axioms visible_exact
#print axioms unique_hit_origin
#print axioms receiver_is_from_tree
#print axioms nominal_is_from_tree
#print axioms family_is_from_tree
#print axioms selected_header_field
#print axioms selected_operation_is_written
#print axioms original_declaration
#print axioms no_extra_position
#print axioms Fixture.resolved_declared_positions
#print axioms Fixture.receiver_origin
#print axioms Fixture.baseline_satisfies_declaration
#print axioms Fixture.baseline_from_fixed_theorem
#print axioms Fixture.strict_containment
#print axioms Fixture.unused_row_can_have_arbitrary_support
#print axioms Fixture.reject_unknown_receiver
#print axioms Fixture.reject_receiver_under_invisible_ancestor
#print axioms Fixture.reject_duplicate_visible_field
#print axioms Fixture.unrelated_field_keeps_selection
#print axioms Fixture.unrelated_field_keeps_schemes
#print axioms Fixture.unrelated_field_keeps_all_original_meanings
#print axioms Fixture.hidden_same_name_field_keeps_schemes
#print axioms Fixture.reject_nonmatching_row_formal
#print axioms Fixture.reject_undeclared_binder
#print axioms Fixture.phantom_fourth_position_impossible
#print axioms Fixture.reject_duplicate_binder_name
#print axioms Fixture.same_name_lowers_to_same_position
#print axioms Fixture.follows_binder_declaration_order
#print axioms Fixture.explicit_pure_expected_conflicts
#print axioms Fixture.reject_unwritten_operation
#print axioms Fixture.reject_invisible_operation
#print axioms Fixture.reject_operation_outside_mono_signature
#print axioms Fixture.same_family_other_operation_keeps_schemes
#print axioms Fixture.literal_body_can_obey_pure_return
#print axioms Fixture.pure_body_does_not_default_unused_binder
#print axioms Fixture.unrelated_declaration_keeps_schemes

#print axioms header_exact
#print axioms upper_exact
#print axioms head_exact
#print axioms lower_exact
#print axioms generated_exact
#print axioms all_rows
#print axioms source_binder_name
#print axioms same_binder_same_position
#print axioms source_domain_cardinality
end Dots.I139.C673
