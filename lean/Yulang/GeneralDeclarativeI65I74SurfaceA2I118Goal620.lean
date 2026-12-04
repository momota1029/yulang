import Yulang.GeneralDeclarativeI65I74SurfaceA2I118Physical620

/-! Fixed I-118 end-to-end statement. The independently authored
source side never invokes the executable report or checker. -/
namespace Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I118
open SurfaceA1Goal570 (Span Located Head Operand key listKey receiverType itemType quoted)
open CommonRoleOutermostResolver (Dictionary)

def GroundOnly (f : File2) : Prop :=
  ∀ i r, atStmt f.base i ≠ some (.recursive r)

def EnumNamedAt (f : File2) (n : String) (i : Nat) : Prop :=
  ∃ t, atStmt f.base i = some (.enum n t)

def SourceValue (env : String → Option String) (t : TypePiece) (n : String) : Prop :=
  match t with
  | .named x => x = n
  | .outVar x => env x = some n

/-- The semantic sibling condition is a conjunction in the *same*
post-selection environment; no order, address, or tape is erased from
the separate physical certificate. -/
def SiblingMeaning (env : String → Option String) (l r : Where) (v₁ v₂ : String) : Prop :=
  SourceValue env l.expected v₁ ∧ SourceValue env r.expected v₂

theorem sibling_meaning_is_order_independent (env : String → Option String)
    (l r : Where) (v₁ v₂ : String) :
    SiblingMeaning env l r v₁ v₂ ↔ SiblingMeaning env r l v₂ v₁ :=
  and_comm

structure Selection where
  root : Nat
  left : Nat
  right : Nat
  vLeft : Nat
  vRight : Nat
  vRoot : Nat
  deriving DecidableEq, Repr

def OriginBodies (a : Located Row) (d : Impl) (before : String) : Span :=
  spanAt a.span (implLead d ++ before ++ implOutPrefix d ++ bodyLead d) (quoted d.body)

def WhereBefore (w : Where) : String := whereText w ++ "\n    "

/-- The independent judgement starts at numbered statements. It has
no successful lowering, supplied tape, packet, model or grant. -/
structure PositiveAt (f : File2) (c : Call) (item : String) (s : Selection) : Prop where
  evidence :
    ∃ (a al ar : Located Row) (root left right : Impl)
        (l r : Where) (lo ro out : Output) (env : String → Option String)
        (nl nr nv : String),
      WrittenImplAt f s.root a root ∧ WrittenImplAt f s.left al left ∧ WrittenImplAt f s.right ar right ∧
      root.whereClause = some l ∧ a.value.second = some r ∧
      left.whereClause = none ∧ al.value.second = none ∧
      right.whereClause = none ∧ ar.value.second = none ∧
      left.output = some lo ∧ right.output = some ro ∧ root.output = some out ∧
      lo.name = l.outName ∧ ro.name = r.outName ∧
      SourceWinner f (.root c.method) s.root ∧
      SourceWinner f (.child l.role item) s.left ∧
      SourceWinner f (.child r.role item) s.right ∧
      lo.rhs = .named nl ∧ ro.rhs = .named nr ∧
      SiblingMeaning env l r nl nr ∧ SourceValue env out.rhs nv ∧
      EnumNamedAt f nl s.vLeft ∧ EnumNamedAt f nr s.vRight ∧ EnumNamedAt f nv s.vRoot

structure Report2 where
  call : Span
  root : Span
  left : Span
  right : Span
  dict : Dictionary
  deriving DecidableEq

structure Wire2 where
  rawOrigins : List S2.OrdinaryOrigin
  eqAddresses : List Nat
  edges : List (Nat × Nat)
  edgeAddresses : List Nat
  rootTape : List SeatMark
  leftTape : List SeatMark
  rightTape : List SeatMark
  writes : List ClaimedWrite
  post : AfterState
  steps : List Step
  deriving DecidableEq

def dictionary (s : Selection) : Dictionary :=
  .node (key s.root) [.node (key s.left) [],.node (key s.right) []]

def ExactPhysical (f : File2) (q e : Nat) (c : Call) (item : String)
    (s : Selection) (rpt : Report2) (w : Wire2) : Prop :=
  PositiveAt f c item s ∧
  ∃ (anchor origin a al ar : Located Row) (root left right : Impl) (l r : Where) (o : Output),
    f.rows[q]? = some anchor ∧ f.rows[e]? = some origin ∧
    WrittenImplAt f s.root a root ∧ WrittenImplAt f s.left al left ∧ WrittenImplAt f s.right ar right ∧
    root.whereClause = some l ∧ a.value.second = some r ∧ root.output = some o ∧
    rpt = ⟨c.span anchor.span,OriginBodies a root (WhereBefore l ++ WhereBefore r),
      OriginBodies al left "",OriginBodies ar right "",dictionary s⟩ ∧
    w.rawOrigins = [.root q (c.span anchor.span),.namedItem q e origin.span] ∧
    w.eqAddresses = [0,1] ∧ w.edges = [] ∧ w.edgeAddresses = [] ∧ w.steps = [] ∧
    ExactTape f (.root c.method) w.rootTape ∧
    ExactTape f (.child l.role item) w.leftTape ∧ ExactTape f (.child r.role item) w.rightTape ∧
    w.writes = [
      whereWrite f.rows.length s.root false (spanAt a.span (implLead root) (whereText l)) s.vLeft,
      whereWrite f.rows.length s.root true (spanAt a.span (implLead root ++ WhereBefore l) (whereText r)) s.vRight,
      rootWrite f.rows.length s.root
        (spanAt a.span (implLead root ++ WhereBefore l ++ WhereBefore r ++ "type " ++ o.name ++ " = ") o.rhs.spell) s.vRoot] ∧
    w.post = stateAfter q e w.writes ∧ Fits q e w.writes w.post

def namedAt (f : File2) (n : String) : Option Nat :=
  (List.range f.rows.length).find? fun i =>
    match atStmt f.base i with | some (.enum v _) => v == n | _ => false

def readChildren (f : File2) (i : Nat) (outName : String) : Option (Span × String × Nat) := do
  let (a,d) ← readImpl f i
  if !a.value.clauses.isEmpty then none else
    let o ← d.output
    if o.name != outName then none else
      let .named v := o.rhs | none
      let e ← namedAt f v
      return (a.value.body a.span d,v,e)

def readValue (xs : List (String × String)) : TypePiece → Option String
  | .named n => some n
  | .outVar n => (xs.find? (fun x => x.1 == n)).map Prod.snd

def captured (w : Where) (v : String) : List (String × String) :=
  match w.expected with | .named _ => [] | .outVar x => [(x,v)]

def noRec (f : File2) : Bool :=
  f.rows.all (fun a => match a.value.base with | .recursive _ => false | _ => true)

def evaluateFile (f : File2) (q : Nat) : Option (Report2 × Wire2) := do
  if !noRec f then none else
    let call ← f.rows[q]?
    let .call c := call.value.base | none
    let .variant item tag := c.operand | none
    let e ← namedAt f item
    let itemAnchor ← f.rows[e]?
    if itemAnchor.value.base != .enum item tag then none else
      let rt := tape f (.root c.method)
      let i ← winner rt
      let (a,d) ← readImpl f i
      let (l,siteL) ← a.value.whereSite a.span false
      let (r,siteR) ← a.value.whereSite a.span true
      let lt := tape f (.child l.role item)
      let rr := tape f (.child r.role item)
      let li ← winner lt
      let ri ← winner rr
      -- Only now, after all three elections, read either named output.
      let (lb,lv,le) ← readChildren f li l.outName
      let (rb,rv,re) ← readChildren f ri r.outName
      let env := captured l lv ++ captured r rv
      if readValue env l.expected != some lv || readValue env r.expected != some rv then none else
        let o ← d.output
        let ov ← readValue env o.rhs
        let oe ← namedAt f ov
        let ws := [whereWrite f.rows.length i false siteL le, whereWrite f.rows.length i true siteR re,
          rootWrite f.rows.length i (a.value.ordinalOutputSpan a.span d o) oe]
        let st := stateAfter q e ws
        if !fitCheck q e ws st then none else
          let cs := c.span call.span
          return (⟨cs,a.value.body a.span d,lb,rb,dictionary ⟨i,li,ri,le,re,oe⟩⟩,
            ⟨[.root q cs,.namedItem q e itemAnchor.span],[0,1],[],[],rt,lt,rr,ws,st,[]⟩)

def evaluate (b : ByteArray) (q : Nat) : Option (Report2 × Wire2) := do
  let f ← decode b
  evaluateFile f q

def checkOriginal (b : ByteArray) (q : Nat) (r : Report2) (w : Wire2) : Bool :=
  decide (evaluate b q = some (r,w))

/-- Only raw bytes and their actual occurrence are inputs. Report and
wire are claims. The completeness direction accepts each independent
positive selection; the converse certifies all fields and the same
ordinary ground input at their physical addresses. -/
def ScopedCanonicalTwoWhereI118 : Prop :=
  (∀ b q rpt w, checkOriginal b q rpt w = true →
    ∃ f c e item tag s, Canonical b f ∧ GroundOnly f ∧ ActualGroundCall f q c e ∧
      c.operand = .variant item tag ∧ ExactPhysical f q e c item s rpt w) ∧
  (∀ b f q c e item tag s, Canonical b f → GroundOnly f → ActualGroundCall f q c e →
    c.operand = .variant item tag → PositiveAt f c item s →
    ∃ rpt w, ExactPhysical f q e c item s rpt w ∧ checkOriginal b q rpt w = true)

end Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I118
