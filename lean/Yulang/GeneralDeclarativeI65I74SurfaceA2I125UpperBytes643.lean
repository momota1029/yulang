import Yulang.GeneralDeclarativeI65I74SurfaceA2I125UpperSyntax643
import Yulang.GeneralDeclarativeI65I74SurfaceA2I125RolePriority643

namespace Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I125Upper643

set_option maxHeartbeats 1500000
set_option linter.unusedSimpArgs false

inductive UpperForm where
  | field (lit : FieldLit)
  | companion (decl : CompanionLit) (value : NomLit)
  deriving DecidableEq, Repr

def UpperForm.extra : UpperForm → String
  | .field _ => ""
  | .companion d _ => d.emit ++ "\n\n"

def UpperForm.receiver : UpperForm → String
  | .field f => f.emit
  | .companion _ v => v.emit

def UpperForm.lookupName : UpperForm → String
  | .field f => f.field
  | .companion d _ => d.method

/-- A source representation, with neither selected method receipt nor type
solver output. Prelude is the literal bytes-to-text prefix after the optional
companion and before the final self-contained call line. -/
structure UpperDoc where
  form : UpperForm
  prelude : String
  binding : String
  request : String
  ordinary : WrittenArg
  deriving DecidableEq, Repr

def FieldLit.Lex (f : FieldLit) : Prop :=
  identifier f.field = true ∧ identifier f.binder = true ∧
    literalOK f.body ∧ bodyFirstDelimiterOK f.body

def CompanionLit.Lex (c : CompanionLit) : Prop :=
  identifier c.owner = true ∧ identifier c.label = true ∧
    identifier c.inputEnum = true ∧ identifier c.receiverBinder = true ∧
    identifier c.method = true ∧ identifier c.argumentBinder = true ∧ literalOK c.body

def NomLit.Lex (v : NomLit) : Prop :=
  identifier v.owner = true ∧ identifier v.label = true ∧ identifier v.inputEnum = true ∧
    identifier v.tag = true

def UpperForm.Lex : UpperForm → Prop
  | .field f => f.Lex
  | .companion c v => c.Lex ∧ v.Lex

def UpperDoc.Lex (d : UpperDoc) : Prop :=
  identifier d.binding = true ∧ identifier d.request = true ∧
    d.ordinary.lex = true ∧ d.form.Lex

instance (s : String) : Decidable (literalOK s) := by
  unfold literalOK
  infer_instance

instance (s : String) : Decidable (bodyFirstDelimiterOK s) := by
  unfold bodyFirstDelimiterOK
  infer_instance

instance (f : FieldLit) : Decidable f.Lex := by
  unfold FieldLit.Lex
  infer_instance

instance (c : CompanionLit) : Decidable c.Lex := by
  unfold CompanionLit.Lex
  infer_instance

instance (v : NomLit) : Decidable v.Lex := by
  unfold NomLit.Lex
  infer_instance

instance (f : UpperForm) : Decidable f.Lex := by
  cases f
  all_goals unfold UpperForm.Lex
  all_goals infer_instance

instance (d : UpperDoc) : Decidable d.Lex := by
  unfold UpperDoc.Lex
  infer_instance

def UpperDoc.callPrefix (d : UpperDoc) : String := "my " ++ d.binding ++ " = ("
def UpperDoc.callMiddle (d : UpperDoc) : String := ")." ++ d.request ++ " ("
def UpperDoc.callSitePrefix (d : UpperDoc) : String := d.form.extra ++ d.prelude ++ "\n"
def UpperDoc.callLine (d : UpperDoc) : String :=
  d.callPrefix ++ d.form.receiver ++ d.callMiddle ++ d.ordinary.emit ++ ")"
def UpperDoc.emit (d : UpperDoc) : String := d.callSitePrefix ++ d.callLine ++ "\n"

def revText (s : String) : String := String.ofList s.toList.reverse

def finalLine (s : String) : Option (String × String) := do
  let (call,prior) ← splitFirst (revText (← unframe s "" "\n")) "\n"
  return (revText prior, revText call)

def readCallLine (s : String) : Option (String × String × String × WrittenArg) := do
  let (n,rt) ← splitFirst (← unframe s "my " ")") " = ("
  let (a,rs) ← splitFirst rt ")."
  let (m,b) ← splitFirst rs " ("
  return (← ident n,a,← ident m,← parseArg b)

/-- Disjoint surface envelopes: a structural lambda field contains a
backslash, and a nominal constructor in this grammar has an enclosing
record. Ordinary arguments of the old envelope never have these markers
on the corresponding branch. This is framing, not method applicability. -/
def upperEnvelopeMarker (s : String) : Bool :=
  if s.toList.head? == some '{' then s.contains '\\' else s.contains '}'

/-- Syntax only. A parsed companion does not become the receiver's method
until owner name and constructor field type have each been checked. -/
def readUpperSyntax (text : String) : Option UpperDoc := do
  let (prior,line) ← finalLine text
  let (binding,args,request,second) ← readCallLine line
  if !upperEnvelopeMarker args then none
  else if args.toList.head? == some '{' then do
    let f ← readField args
    some (⟨.field f,prior,binding,request,second⟩ : UpperDoc)
  else do
    let v ← readNom args
    let (head,rest) ← splitFirst prior "\n"
    let (member,rest) ← splitFirst rest "\n"
    let prelude ← unframe rest "\n" ""
    let c ← readCompanion (head ++ "\n" ++ member)
    some (⟨.companion c v,prelude,binding,request,second⟩ : UpperDoc)


def readUpperDoc (bytes : ByteArray) : Option UpperDoc := do
  let text ← String.fromUTF8? bytes
  let d ← readUpperSyntax text
  if d.Lex ∧ d.emit.toUTF8.data = bytes.data then some d else none

theorem read_upper_lexical_exact {bytes : ByteArray} {d : UpperDoc}
    (h : readUpperDoc bytes = some d) : d.Lex ∧ bytes = d.emit.toUTF8 := by
  obtain ⟨s,_,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨e,_,h⟩ := Option.bind_eq_some_iff.mp h
  split at h
  · rename_i same
    have ed := Option.some.inj h
    subst e
    exact ⟨same.1,ByteArray.ext_iff.mpr same.2.symm⟩
  · contradiction

theorem read_upper_accepts_whole_bytes {bytes : ByteArray} {d : UpperDoc}
    (h : readUpperDoc bytes = some d) : bytes = d.emit.toUTF8 :=
  (read_upper_lexical_exact h).2

/-- Source-level member identity, distinct from comparing the result
or choosing a role impl. The struct constructor matches its own field. -/
def WrittenUpperMember (d : UpperDoc) : Prop :=
  d.request = d.form.lookupName ∧
  match d.form with
  | .field _ => True
  | .companion c v => v.owner = c.owner ∧ v.label = c.label ∧ v.inputEnum = c.inputEnum

def ownUpperMember (d : UpperDoc) : Bool :=
  (d.request == d.form.lookupName) &&
  match d.form with
  | .field _ => true
  | .companion c v => v.owner == c.owner && v.label == c.label && v.inputEnum == c.inputEnum

theorem own_member_exact (d : UpperDoc) :
    ownUpperMember d = true ↔ WrittenUpperMember d := by
  cases h : d.form <;> simp [ownUpperMember,WrittenUpperMember,h,and_assoc]

/-- Use the actual source prefix up to the member in its own declaration
(or its literal field). Everything here is computed from the whole file,
not from a caller-supplied candidate position. -/
def UpperDoc.memberBefore (d : UpperDoc) : String :=
  match d.form with
  | .field _ => d.callSitePrefix ++ d.callPrefix ++ "{"
  | .companion c _ => c.header ++ "\n" ++ c.methodPrefix

def UpperDoc.memberAfter (d : UpperDoc) : String :=
  match d.form with
  | .field f => ": \\" ++ f.binder ++ " -> " ++ (Body.string f.body).emit ++ "}" ++
      d.callMiddle ++ d.ordinary.emit ++ ")\n"
  | .companion c _ => c.memberSuffix ++ "\n\n" ++ d.prelude ++ "\n" ++ d.callLine ++ "\n"

def UpperDoc.memberSite (d : UpperDoc) : Site :=
  I122.slice d.memberBefore.utf8ByteSize d.form.lookupName

def UpperDoc.receiverSite (d : UpperDoc) : Site :=
  I122.slice (d.callSitePrefix ++ d.callPrefix).utf8ByteSize d.form.receiver

def UpperDoc.argumentSite (d : UpperDoc) : Site :=
  I122.slice (d.callSitePrefix ++ d.callPrefix ++ d.form.receiver ++
    d.callMiddle).utf8ByteSize d.ordinary.emit

def UpperDoc.requestSite (d : UpperDoc) : Site :=
  I122.slice (d.callSitePrefix ++ d.callPrefix ++ d.form.receiver ++ ").").utf8ByteSize d.request

theorem member_spelling (d : UpperDoc) :
    d.emit = d.memberBefore ++ d.form.lookupName ++ d.memberAfter := by
  cases h : d.form <;>
    simp [UpperDoc.emit,UpperDoc.memberBefore,UpperDoc.memberAfter,UpperDoc.callLine,UpperDoc.callSitePrefix,
      UpperForm.receiver,UpperForm.lookupName,UpperForm.extra,FieldLit.emit,CompanionLit.emit,
      String.append_assoc,h]

theorem splice_window (b t a : String) :
    ((b ++ t ++ a).toUTF8.extract b.utf8ByteSize
      (b.utf8ByteSize + t.utf8ByteSize)) = t.toUTF8 := by
  let src := (b ++ t ++ a).toUTF8
  have h := SurfaceA1Goal570.S1.S2.Source576.covered_window_reads_the_middle_token
    (source := src) (before := b.toUTF8) (token := t.toUTF8) (after := a.toUTF8)
    (lo := 0) (hi := src.size) (Nat.zero_le _) (Nat.le_refl _) (by
      rw [ByteArray.extract_zero_size]
      simp [src,String.toUTF8_eq_toByteArray,String.toByteArray_append])
  simpa [src,String.toUTF8_eq_toByteArray] using h

theorem declared_member_site_exact (d : UpperDoc) :
    d.emit.toUTF8.extract d.memberSite.lo d.memberSite.hi = d.form.lookupName.toUTF8 := by
  rw [member_spelling d]
  exact splice_window _ _ _

theorem original_receiver_site_exact (d : UpperDoc) :
    d.emit.toUTF8.extract d.receiverSite.lo d.receiverSite.hi = d.form.receiver.toUTF8 := by
  have e : d.emit = (d.callSitePrefix ++ d.callPrefix) ++ d.form.receiver ++
    (d.callMiddle ++ d.ordinary.emit ++ ")\n") := by
    simp [UpperDoc.emit,UpperDoc.callLine,String.append_assoc]
  rw [e]
  exact splice_window _ _ _

theorem original_argument_site_exact (d : UpperDoc) :
    d.emit.toUTF8.extract d.argumentSite.lo d.argumentSite.hi = d.ordinary.emit.toUTF8 := by
  have e : d.emit = (d.callSitePrefix ++ d.callPrefix ++ d.form.receiver ++ d.callMiddle) ++
    d.ordinary.emit ++ ")\n" := by
    simp [UpperDoc.emit,UpperDoc.callLine,String.append_assoc]
  rw [e]
  exact splice_window _ _ _

theorem original_requested_method_site_exact (d : UpperDoc) :
    d.emit.toUTF8.extract d.requestSite.lo d.requestSite.hi = d.request.toUTF8 := by
  have e : d.emit = (d.callSitePrefix ++ d.callPrefix ++ d.form.receiver ++ ").") ++
    d.request ++ (" (" ++ d.ordinary.emit ++ ")\n") := by
    simp [UpperDoc.emit,UpperDoc.callLine,UpperDoc.callMiddle,String.append_assoc]
  rw [e]
  exact splice_window _ _ _

/-- The accepted declaration and all real call operands are extracted from
the *original* bytes; no shortened or re-tokenized buffer supplies a site. -/
theorem upper_byte_origin {d : UpperDoc} {bytes : ByteArray}
    (h : bytes = d.emit.toUTF8) (mem : WrittenUpperMember d) :
    bytes.extract d.memberSite.lo d.memberSite.hi = d.request.toUTF8 ∧
    bytes.extract d.receiverSite.lo d.receiverSite.hi = d.form.receiver.toUTF8 ∧
    bytes.extract d.argumentSite.lo d.argumentSite.hi = d.ordinary.emit.toUTF8 ∧
    bytes.extract d.requestSite.lo d.requestSite.hi = d.request.toUTF8 := by
  rw [h]
  refine ⟨(declared_member_site_exact d).trans (congrArg String.toUTF8 mem.1.symm),
    original_receiver_site_exact d,original_argument_site_exact d,original_requested_method_site_exact d⟩

end Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I125Upper643
