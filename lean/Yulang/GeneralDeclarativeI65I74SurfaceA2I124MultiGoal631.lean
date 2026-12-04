import Yulang.GeneralDeclarativeI65I74SurfaceA2I124MultiRun631

namespace Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi
open SurfaceA1Goal570 (returned)

def Pat.lex : Pat → Bool
  | .var v | .nominal v => identifier v
  | .list p => p.lex
  | .record f p => identifier f && p.lex

def WrittenArg.lex : WrittenArg → Bool
  | .atom n t | .direct n t | .listed n t => names [n,t]
  | .record l c a => names [l,c,a]

def Row2.lex : Row2 → Bool
  | .legacy d => declLex d
  | .role r => r.arity == 2 && declLex (.role r.declaration)
  | .impl d => identifier d.role && d.heads.all Pat.lex &&
      d.wheres.all (fun w => identifier w.role && w.args.all Pat.lex &&
        w.named.elim true (fun (n,r) => identifier n && rhsLex r)) &&
      d.outputs.all outLex && d.body.elim true bodyFieldLex


/-- The written multi-role header distinguishes the lexer branch for its
impls. No legacy impl is simultaneously in the two-position grammar. -/
def MultiHeaderPartition (f : Source2) : Prop :=
  (∀ (j : Nat) (d : Impl2),f.rows[j]? = some (Row2.impl d) →
    ∃ (k : Nat) (r : Role2),f.rows[k]? = some (Row2.role r) ∧ r.declaration.name = d.role) ∧
  (∀ (j : Nat) (d : Impl629),f.rows[j]? = some (Row2.legacy (Decl629.impl d)) →
    ∀ (k : Nat) (r : Role2),f.rows[k]? = some (Row2.role r) → r.declaration.name ≠ d.role)

/-- Independent byte spelling and occurrence. The decoder is not used
as a source assumption. -/
def CanonicalMulti (bytes : ByteArray) (q : Nat) (f : Source2) : Prop :=
  bytes = f.emit.toUTF8 ∧ q = f.consumerRow ∧ f.rows.all Row2.lex = true ∧
  f.recursion.lexical = true ∧ (Row.call f.producer).lexical = true ∧
  (names [f.consumer.name,f.consumer.method] && f.consumer.first.lex && f.consumer.second.lex) = true ∧
  MultiHeaderPartition f

def RecArgumentWritten (f : Source2) (c n : String) : Prop :=
  c = f.recursion.name ∧ n = f.producer.binding

inductive WrittenShape (f : Source2) : WrittenArg → Shape → Prop where
  | enum (name tag : String) (i : Nat) :
    EnumWritten f.shadow name tag i → WrittenShape f (.atom name tag) (.nominal name)
  | root (c n : String) :
    RecArgumentWritten f c n → WrittenShape f (.direct c n) (.cycle (returned f.recRow))
  | listItem (c n : String) :
    RecArgumentWritten f c n → WrittenShape f (.listed c n) (.list (.cycle (returned f.recRow)))
  | recordField (field c n : String) :
    RecArgumentWritten f c n →
      WrittenShape f (.record field c n) (.record field (.cycle (returned f.recRow)))

def RoleRowWritten (f : Source2) (i : Nat) (r : Role2) : Prop :=
  f.rows[i]? = some (Row2.role r) ∨
    (r.arity = 1 ∧ f.rows[i]? = some (.legacy (.role r.declaration)))

def MultiRoleWritten (f : Source2) (name : String) (i : Nat) (r : Role2) : Prop :=
  RoleRowWritten f i r ∧ r.declaration.name = name ∧
    ∀ j d,RoleRowWritten f j d → d.declaration.name = name → j = i

def MultiHeadWritten (f : Source2) (i : Nat) (d : Impl2) (ri : Nat) (r : Role2) : Prop :=
  f.rows[i]? = some (Row2.impl d) ∧ MultiRoleWritten f d.role ri r ∧
  r.declaration.method = f.consumer.method ∧ r.arity = 2

def RawWhereWritten (f : Source2) (d : Impl2) (w : Where2) : Prop :=
  (∃ i r,MultiRoleWritten f w.role i r ∧ w.args.length = r.arity ∧
    (∀ n e,w.named = some (n,e) → ∃ k df,MemberWritten r.declaration n k df)) ∧
  Paterson d.heads w.args
    (d.wheres.filterMap (fun a => match a.named with
      | some (_,.outVar n) => some n | _ => none))

def MultiBodyWritten (f : Source2) (d : Impl2) (r : Role2) : Prop :=
  RawBody r.declaration ⟨d.role,.listVar "shadow",[],d.outputs,d.body⟩ ∧
  ((d.outputs = [] ∧ r.declaration.types = []) ∨
   (∃ n a i t k df,d.outputs = [(n,.ordinary (.named a))] ∧
      r.declaration.types.length = 1 ∧ MemberWritten r.declaration n k df ∧
      EnumWritten f.shadow a t i) ∨
   (∃ n b m,d.outputs = [(n,.project b m)] ∧ r.declaration.types = [(n,none)] ∧
      d.wheres.length = 1))

/-- Joint ordinary match from two authored declaration positions, with
no expected machine tape, certification history, or output in the relation. -/
def PairMatch (f : Source2) (left right : Shape) (owner : Nat) : Prop :=
  ∃ d ri r a b u v, MultiHeadWritten f owner d ri r ∧ d.heads = [a,b] ∧
    WrittenVisit a left u ∧ WrittenVisit b right v ∧ u ≠ .miss ∧ v ≠ .miss

def PairInspectsCycle (f : Source2) (left right : Shape) (owner : Nat) : Prop :=
  ∃ d ri r a b u v, MultiHeadWritten f owner d ri r ∧ d.heads = [a,b] ∧
    WrittenVisit a left u ∧ WrittenVisit b right v ∧ u ≠ .miss ∧ v ≠ .miss ∧
    (∃ path node,u = .reaches path node ∨ v = .reaches path node)

inductive CycleCaptured : Pat → Shape → String → Prop where
  | capture (x : String) (n : Nat) : CycleCaptured (.var x) (.cycle n) x
  | inList {p : Pat} {s : Shape} {n : String} :
    CycleCaptured p s n → CycleCaptured (.list p) (.list s) n
  | inRecord {p : Pat} {s : Shape} {n : String} (l : String) :
    CycleCaptured p s n → CycleCaptured (.record l p) (.record l s) n

def PairWhereReaches (f : Source2) (left right : Shape) (owner : Nat) : Prop :=
  PairMatch f left right owner ∧ ∃ (d : Impl2) (a b : Pat) (w : Where2) (k j : Nat) (binder : String),
    f.rows[owner]? = some (Row2.impl d) ∧ d.heads = [a,b] ∧ d.wheres[k]? = some w ∧
    w.args[j]? = some (Pat.var binder) ∧
    (CycleCaptured a left binder ∨ CycleCaptured b right binder)

def RawCycleAtPosition (f : Source2) (left right : Shape) : Prop :=
  (∃ n,left = .cycle n ∨ right = .cycle n) ∨
  ∃ i,PairInspectsCycle f left right i ∨ PairWhereReaches f left right i

def WideResultWritten (f : Source2) (left right : Shape) : Result → Prop
  | .rejectedK2 => RawCycleAtPosition f left right
  | .kept k => ¬ RawCycleAtPosition f left right ∧ PairMatch f left right k ∧
      ∀ j,PairMatch f left right j → j = k
  | .ambiguous => ¬ RawCycleAtPosition f left right ∧
      ∃ i j,i ≠ j ∧ PairMatch f left right i ∧ PairMatch f left right j

def RawProjectedHolder (f : Source2) (p : ProjectionAt) (d : Impl2) (k : Nat)
    (w : Where2) (ri : Nat) : Prop :=
  d.wheres[k]? = some w ∧ Pat.var p.binder ∈ w.args ∧
    (∃ r mi df,MultiRoleWritten f w.role ri r ∧ MemberWritten r.declaration p.member mi df) ∧
    (w.named = none ∨ ∃ e,w.named = some (p.member,e))

def RawProjectionPhase (f : Source2) (p : ProjectionAt) (x : RawProducer)
    (left right : Shape) : Prop :=
  (p.owner = x.root ∧ ∀ j d,PairMatch f left right j →
    f.rows[j]? = some (Row2.impl d) → d.wheres = []) ∨
  (p.owner ≠ x.root ∧ PairWhereReaches f left right p.owner ∧
    ∃ d k w ri,f.rows[p.owner]? = some (Row2.impl d) ∧ RawProjectedHolder f p d k w ri ∧
      ∀ j u r,RawProjectedHolder f p d j u r → j = k)

def ArgsActuallyWritten (f : Source2) : Prop :=
  ((∃ c n,RecArgumentWritten f c n ∧ (f.consumer.first = .direct c n ∨
      f.consumer.first = .listed c n ∨ ∃ l, f.consumer.first = .record l c n)) ∧
    ∃ n t,f.consumer.second = .atom n t) ∨
  ((∃ n t,f.consumer.first = .atom n t) ∧
    ∃ c n,RecArgumentWritten f c n ∧ (f.consumer.second = .direct c n ∨
      f.consumer.second = .listed c n ∨ ∃ l,f.consumer.second = .record l c n))

/-- The original declaration evidence contains no candidate list, event
tape, selected body, solver model, reserved equality or K2 receipt. -/
def RawMulti (f : Source2) (p : ProjectionAt) (x : RawProducer) (left right : Shape) : Prop :=
  ProjectionWritten f.shadow p ∧ RawProducerWritten f.shadow p x ∧
  I121.WrittenRecUse (recView f.shadow) ∧ f.recursion.annotation = x.outputName ∧ ArgsActuallyWritten f ∧
  WrittenShape f f.consumer.first left ∧ WrittenShape f f.consumer.second right ∧
  f.consumer.method ≠ f.producer.method ∧
  (∀ (j : Nat) (d : Role629),f.rows[j]? = some (Row2.legacy (Decl629.role d)) → d.method ≠ f.consumer.method) ∧
  (∀ (j : Nat) (r : Role2),f.rows[j]? = some (Row2.role r) → r.declaration.method ≠ f.producer.method) ∧
  (∀ (j : Nat) (d : Impl2),f.rows[j]? = some (Row2.impl d) →
    ∃ k r,MultiHeadWritten f j d k r ∧ d.heads.length = 2 ∧
      (d.heads.flatMap Pat.vars).Nodup ∧ MultiBodyWritten f d r ∧
      ∀ w ∈ d.wheres,RawWhereWritten f d w) ∧
  ((∃ i,PairMatch f left right i) ∨ RawCycleAtPosition f left right) ∧
  RawProjectionPhase f p x left right

def MultiReportWritten (f : Source2) (x : RawProducer) (left right : Shape) (c : NewReport) : Prop :=
  c.producer = f.producerRow ∧ c.consumer = f.consumerRow ∧ c.root = x.root ∧
  WideResultWritten f left right c.outcome

def MultiPositionsWritten (f : Source2) (left right : Shape) (w : MultiWire) : Prop :=
  (∃ a b,w.inputs = [a,b] ∧ a.position = 0 ∧ b.position = 1 ∧
    a.bytes = f.argSite 0 ∧ b.bytes = f.argSite 1 ∧ a.shape = left ∧ b.shape = right ∧
    a.actual = (match left with | .cycle n => n | _ => 32*f.size) ∧
    b.actual = (match right with | .cycle n => n | _ => 32*f.size+1) ∧
    ∀ s ∈ w.visits,∀ v ∈ s.visits,
      (v.position = 0 ∧ v.argSite = a.bytes ∧ v.endpoint = a.actual) ∨
      (v.position = 1 ∧ v.argSite = b.bytes ∧ v.endpoint = b.actual)) ∧
  w.positional = [⟨0,f.argSite 0,.ordinaryValue,0,1⟩,⟨0,f.argSite 0,.ordinaryValue,1,0⟩,
    ⟨1,f.argSite 1,.ordinaryValue,2,3⟩,⟨1,f.argSite 1,.ordinaryValue,3,2⟩]

/-- Fixed stage-2 ordinary two-position statement. The lexical relation
indexes both written argument positions and the ordinary constructor paths
before comparison to any result. The claimed wire is entirely checked;
the source premise supplies no report, election, already generated
ordinary constraints, K2 evidence, or adopted default flag. -/
def ScopedTwoOrdinaryStructuralInputsI124 : Prop :=
  ∀ bytes q,
    (∀ f,CanonicalMulti bytes q f → ∀ p x left right,RawMulti f p x left right →
      ∃ c w,MultiReportWritten f x left right c ∧ MultiPositionsWritten f left right w ∧
        checkMulti bytes q c w = true) ∧
    (∀ c w,checkMulti bytes q c w = true →
      ∃ f p x left right,CanonicalMulti bytes q f ∧ RawMulti f p x left right ∧
        MultiReportWritten f x left right c ∧ MultiPositionsWritten f left right w)

/-- The two actual written positions use distinct entries in the fixed
ordinary slot order. This source relation compares the two inequalities
for each ordinary equality and does not describe head selection. -/
def ActualPositionModels (values : Fin 4 → TypeConstraintInference.Value Unit) : Prop :=
  let M := RegularInferenceModel.model Unit () (fun _ _ => ()) (fun _ _ => True)
  M.subTy (values 0) (values 1) ∧ M.subTy (values 1) (values 0) ∧
    M.subTy (values 2) (values 3) ∧ M.subTy (values 3) (values 2)

/-- Fixed solver target for the two written positions of an original call;
the lowering uses its actual written byte spans and separate endpoints. -/
def ScopedActualPositionPrincipalityI124 : Prop :=
  ∀ f : Source2,∀ values : Fin 4 → TypeConstraintInference.Value Unit,
    ActualPositionModels values ↔
      (solveWrittenInputs (positionEqualities f)).Models (fun _ _ => True) values

/-- On the ordinary two-position equations, the generated constraints
lose neither a regular source model nor an actual equality at either
position. This invokes the real §10.23 compiler and §10.21 solver. -/
theorem actual_position_principality_holds631 : ScopedActualPositionPrincipalityI124 := by
  intro f values
  have h := written_position_solver_holds631 4 (positionEqualities f) values
  have eq : ActualPositionModels values ↔ AuthoredInputsHold (positionEqualities f) values := by
    simp [ActualPositionModels,AuthoredInputsHold,positionEqualities,and_assoc]
  exact eq.trans h

end Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi
