import Yulang.GeneralDeclarativeI65I74G21RigidIntSite535
import Yulang.GeneralDeclarativeI65State365

set_option backward.isDefEq.respectTransparency false
namespace Yulang.G21OriginalKind535
open GeneralDeclarativeI65 (State Request Origin Model Fits visible)
open GeneralDeclarations (Declaration)
open GeneralDeclarationPatterns (Pattern)
open GeneralDeclarativeWhere319 (Capture)
open GeneralDeclarativeWitnessConstructorModes357 (Use readUse)

structure OriginalKindWire where
  candidateOrdinal : Nat
  argumentOrdinal : Nat
  lowerOrigin : Nat
  upperOrigin : Nat
  deriving DecidableEq

structure OriginalKindInput (s : State) (q : Request) (w : OriginalKindWire) where
  decl : Declaration
  input : Capture
  written : Pattern
  left : Origin
  right : Origin
  candidateAt : (visible s q)[w.candidateOrdinal]? = some decl
  requestAt : q.demand.arguments[w.argumentOrdinal]? = some input
  headAt : decl.head[w.argumentOrdinal]? = some written
  lowerAt : s.origins[w.lowerOrigin]? = some left
  upperAt : s.origins[w.upperOrigin]? = some right
  lowerSlot : left.slot = input.lower
  upperSlot : right.slot = input.upper
  lowerIssuer : left.issuer = q.occurrence
  upperIssuer : right.issuer = q.occurrence

/-- Named by the original visible and argument ordinals. The certificate
does not select a declaration or supply the kind, syntax, or issuer. -/
def readOriginalKindInput (s : State) (q : Request) (w : OriginalKindWire) :
    Option (OriginalKindInput s q w) :=
  match hd : (visible s q)[w.candidateOrdinal]?, hi : q.demand.arguments[w.argumentOrdinal]?,
      hl : s.origins[w.lowerOrigin]?, hr : s.origins[w.upperOrigin]? with
  | some d,some a,some l,some r =>
    match hw : d.head[w.argumentOrdinal]? with
    | some p =>
      if ok : l.slot = a.lower ∧ r.slot = a.upper ∧ l.issuer = q.occurrence ∧ r.issuer = q.occurrence then
        some ⟨d,a,p,l,r,hd,hi,hw,hl,hr,ok.1,ok.2.1,ok.2.2.1,ok.2.2.2⟩
      else none
    | none => none
  | _,_,_,_ => none

def checkOriginalKindTape (s : State) (q : Request) (w : OriginalKindWire)
    (tape : List Site) : Bool :=
  match readOriginalKindInput s q w with
  | some a =>
    match a.written with
    | .app key children =>
      checkTape s.current.environment s.modes key children.length a.left.endpoint a.right.endpoint tape
    | _ => false
  | none => false

def checkIntInWrittenHead (s : State) (l r : Origin) (child : Site) (written : Pattern) : Bool :=
  match written with
  | .app key children =>
    match children[child.ordinal]? with
    | some p => checkIntSite s.current.environment s.modes key children.length
        l.endpoint r.endpoint child p
    | none => false
  | _ => false

def checkOriginalInt (s : State) (q : Request) (w : OriginalKindWire) (child : Site) : Bool :=
  match readOriginalKindInput s q w with
  | some a => checkIntInWrittenHead s a.left a.right child a.written
  | none => false

theorem original_kind_input_reads_both_native_sides_in_every_model {s q w}
    (a : OriginalKindInput s q w) (m : Model) (fit : Fits s m) :
    m.nativeSyntax a.input.lower = some a.left.endpoint ∧
    m.nativeSyntax a.input.upper = some a.right.endpoint := by
  have l := fit.2 _ (List.mem_of_getElem? a.lowerAt)
  have r := fit.2 _ (List.mem_of_getElem? a.upperAt)
  rw [a.lowerSlot] at l
  rw [a.upperSlot] at r
  exact ⟨l,r⟩

theorem accepted_int_in_original_head_retains_exact_authority {s q w child}
    (ok : checkOriginalInt s q w child = true) :
    ∃ (a : OriginalKindInput s q w) (key : Nat) (children : List Pattern) (p : Nat)
        (u : Use s.current.environment p 0),
      readOriginalKindInput s q w = some a ∧ a.written = .app key children ∧
      children[child.ordinal]? = some (.app p []) ∧
      readUse s.current.environment p 0 = some u ∧ u.mode = .primitive (.scalar .int) ∧
      atPosition key child.ordinal a.left.endpoint = some intArgument ∧
      atPosition key child.ordinal a.right.endpoint = some intArgument := by
  unfold checkOriginalInt at ok
  cases original : readOriginalKindInput s q w with
  | none => simp [original] at ok
  | some a =>
    have test : checkIntInWrittenHead s a.left a.right child a.written = true := by
      simpa only [original] using ok
    cases written : a.written with
    | app key children =>
      rw [written] at test
      cases h : children[child.ordinal]? with
      | none => simp [checkIntInWrittenHead,h] at test
      | some pat =>
        have accepted : checkIntSite s.current.environment s.modes key children.length
            a.left.endpoint a.right.endpoint child pat = true := by simpa only [checkIntInWrittenHead,h] using test
        obtain ⟨_,_,p,u,exactPattern,reader,mode,lower,upper⟩ :=
          checked_int_site_retains_authored_primitive_and_both_literals accepted
        exact ⟨a,key,children,p,u,rfl,written,h.trans (congrArg some exactPattern),reader,mode,lower,upper⟩
    | _ => simp [checkIntInWrittenHead,written] at test

end Yulang.G21OriginalKind535
