import Yulang.StructuralReadArrows

/-!
Generate value and row constraints from an open resolved term. The two
graphs share vertices but disagree on the successors of a request or
branch. A request returns an arbitrary object supplied by its protocol.
A variable is a monomorphic computation and can have any signed row or
higher-order type. These assumptions concern the external context only.
-/
namespace Yulang.UnifiedInference.SccProjection.Structural.Core.Source

open Call (Op)
open ArrowPackets (Term Machine)
open OperationPackets (Interface)
open InfiniteRowHygiene (Included emptyRow)
open StructuralBase (Subtype)

variable {Atom : Type} {n : Nat}

inductive Expr (Atom : Type) where
  | lit (a : Atom)
  | var (slot : Nat)
  | ask (k : Op) (payload : Expr Atom)
  | branch (guard yes no : Expr Atom)

def Expr.term : Expr Atom → Term n Op Atom
  | .lit a => .lit a
  | .var i => .var i
  | .ask k e => .request k e.term
  | .branch c x y => .branch c.term x.term y.term

/-- Inspect a resolved machine term before building constraints. An
unsupported constructor is distinct from a generated but unsatisfiable
constraint system. -/
def extract : Term n Op Atom → Option (Expr Atom)
  | .lit a => some (.lit a)
  | .var i => some (.var i)
  | .request k e => (extract e).map (.ask k)
  | .branch c x y => do return .branch (← extract c) (← extract x) (← extract y)
  | _ => none

theorem extracted (e : Expr Atom) : extract (n := n) e.term = some e := by
  induction e <;> simp [Expr.term,extract, *]

theorem extract_iff (t : Term n Op Atom) (e : Expr Atom) : extract t = some e ↔ t = e.term := by
  refine ⟨?_,fun h => h.symm ▸ extracted _⟩
  induction t generalizing e <;> intro ok <;> simp only [extract,reduceCtorEq] at ok
  case lit | var => cases ok; rfl
  case request ih =>
    obtain ⟨x,child,rfl⟩ := Option.map_eq_some_iff.mp ok
    rw [Expr.term, ih x child]
  case branch gc gx gy =>
    obtain ⟨c,hc,rest⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨x,hx,rest⟩ := Option.bind_eq_some_iff.mp rest
    obtain ⟨y,hy,eq⟩ := Option.bind_eq_some_iff.mp rest
    cases eq
    rw [Expr.term,gc c hc,gx x hx,gy y hy]

inductive Node where
  | lit (b : Inference.Base)
  | var (slot : Nat)
  | ask (k : Op) (payload : Nat)
  | branch (guard yes no : Nat)

def Node.values : Node → List Nat
  | .branch _ x y => [x,y]
  | _ => []

def Node.rows : Node → List Nat
  | .branch c x y => [c,x,y]
  | .ask _ j => [j]
  | _ => []

abbrev Net := Array Node

variable (label : Atom → Inference.Base)

private def add (g : Net) (node : Node) := (g.push node, g.size)

def emit : Expr Atom → Net → Net × Nat
  | .lit a, g => add g (.lit (label a))
  | .var i, g => add g (.var i)
  | .ask k e, g =>
    let x := emit e g
    add x.1 (.ask k x.2)
  | .branch c x y, g =>
    let test := emit c g
    let yes := emit x test.1
    let no := emit y yes.1
    add no.1 (.branch test.2 yes.2 no.2)

def generate (e : Expr Atom) := emit label e #[]

inductive At (g : Net) : Nat → Expr Atom → Prop where
  | lit : g[i]? = some (.lit (label a)) → At g i (.lit a)
  | var : g[i]? = some (.var k) → At g i (.var k)
  | ask : g[i]? = some (.ask k j) → At g j x → At g i (.ask k x)
  | branch : g[i]? = some (.branch a b d) → At g a c → At g b x → At g d y →
      At g i (.branch c x y)

variable {label} {g h : Net} {e : Expr Atom} {i : Nat}

theorem At.lt (atNode : At label g i e) : i < g.size := by
  cases atNode <;> exact (Array.getElem?_eq_some_iff.mp ‹_›).choose

private def Extends (g h : Net) := ∀ ⦃i : Nat⦄ ⦃x : Node⦄, g[i]? = some x → h[i]? = some x

private theorem Extends.trans {k : Net} (a : Extends g h) (b : Extends h k) : Extends g k :=
  fun _ _ eq => b (a eq)

private theorem push (node : Node) : Extends g (g.push node) := by
  intro i x eq
  have ne := Nat.ne_of_lt (Array.getElem?_eq_some_iff.mp eq).choose
  simp [Array.getElem?_push, ne, eq]

private theorem At.more (atNode : At label g i e) (inc : Extends g h) : At label h i e := by
  induction atNode with
  | lit eq => exact .lit (inc eq)
  | var eq => exact .var (inc eq)
  | ask eq _ ih => exact .ask (inc eq) ih
  | branch eq _ _ _ hc hx hy => exact .branch (inc eq) hc hx hy

/-- Even an unused subterm has an in-bounds vertex in the generated graph. -/
def Closed (g : Net) := ∀ ⦃i : Nat⦄ ⦃x : Node⦄, g[i]? = some x → ∀ j ∈ x.rows, j < g.size

private theorem Closed.pushNode (good : Closed g) (x : Node) (small : ∀ j ∈ x.rows, j < g.size) :
    Closed (g.push x) := by
  intro i y eq j child
  rw [Array.size_push]
  apply Nat.lt_succ_of_lt
  rw [Array.getElem?_push] at eq
  split at eq
  · cases eq; exact small j child
  · exact good eq j child

private theorem generated (label : Atom → Inference.Base) (e : Expr Atom) (g : Net)
    (good : Closed g) :
    let p := emit label e g
    Extends g p.1 ∧ Closed p.1 ∧ At label p.1 p.2 e := by
  induction e generalizing g with
  | lit a =>
    exact ⟨push _,good.pushNode _ (by simp [Node.rows]),.lit Array.getElem?_push_size⟩
  | var k =>
    exact ⟨push _,good.pushNode _ (by simp [Node.rows]),.var Array.getElem?_push_size⟩
  | ask k e ih =>
    obtain ⟨inc,closed,child⟩ := ih g good
    exact ⟨inc.trans (push _),closed.pushNode _ (by simpa [Node.rows] using child.lt),
      .ask Array.getElem?_push_size (child.more (push _))⟩
  | branch c x y gc gx gy =>
    obtain ⟨ia,ca,a⟩ := gc g good
    obtain ⟨ib,cb,b⟩ := gx _ ca
    obtain ⟨id,cd,d⟩ := gy _ cb
    have ac := a.more (ib.trans id)
    have bc := b.more id
    refine ⟨((ia.trans ib).trans id).trans (push _),cd.pushNode _ ?_,
      .branch Array.getElem?_push_size (ac.more (push _)) (bc.more (push _)) (d.more (push _))⟩
    simp [Node.rows,ac.lt,bc.lt,d.lt]

theorem generate_ok (label : Atom → Inference.Base) (e : Expr Atom) :
    let p := generate label e
    Closed p.1 ∧ At label p.1 p.2 e :=
  (generated label e #[] (by simp [Closed])).2

theorem Closed.rows (good : Closed g) : Bounded (g.map Node.rows) := by
  intro i j mem
  simp only [SccProjection.next,Array.getElem?_map] at mem
  rw [Array.size_map]
  cases same : g[i]? with
  | none => simp [same] at mem
  | some x => exact good same _ (by simpa [same] using mem)

theorem Closed.values (good : Closed g) : Bounded (g.map Node.values) := by
  intro i j mem
  simp only [SccProjection.next,Array.getElem?_map] at mem
  rw [Array.size_map]
  cases same : g[i]? with
  | none => simp [same] at mem
  | some x =>
    apply good same
    cases x <;> simp [same,Node.values,Node.rows] at mem ⊢
    exact Or.inr mem

/-- Test every vertex reached by a path, including the queried vertex. -/
def Every (graph : Graph) (i : Nat) (p : Nat → Prop) := ∀ j, Path graph i j → p j

theorem every_iff {node : Node} (atNode : g[i]? = some node)
    (edges : Node → List Nat) (p : Nat → Prop) :
    Every (g.map edges) i p ↔ p i ∧ ∀ k ∈ edges node, Every (g.map edges) k p := by
  have same : SccProjection.next (g.map edges) i = edges node := by simp [SccProjection.next,atNode]
  rw [← same]
  constructor
  · exact fun h => ⟨h i .start,fun j edge k path => h k ((Path.step .start edge).trans path)⟩
  · rintro ⟨here,later⟩ j path
    suffices j = i ∨ ∃ k ∈ SccProjection.next (g.map edges) i, Path (g.map edges) k j by
      rcases this with rfl | ⟨k,edge,rest⟩
      · exact here
      · exact later k edge j rest
    induction path with
    | start => exact .inl rfl
    | step _ edge ih =>
      rcases ih with rfl | ⟨k,e,rest⟩
      · exact .inr ⟨_,edge,.start⟩
      · exact .inr ⟨k,e,.step rest edge⟩

private theorem covers (label : Atom → Inference.Base) (e : Expr Atom)
    (p : Nat → Prop) (g h : Net) (good : Closed g)
    (ext : Extends (emit label e g).1 h)
    (all : Every (h.map Node.rows) (emit label e g).2 p) :
    ∀ j, g.size ≤ j → j < (emit label e g).1.size → p j := by
  induction e generalizing g with
  | lit | var =>
    intro j before after
    change j < (g.push _).size at after
    rw [Array.size_push] at after
    have eq : j = g.size := by omega
    subst j
    exact all _ .start
  | ask k e ih =>
    let w := emit label e g
    have atRoot : h[w.1.size]? = some (.ask k w.2) := ext Array.getElem?_push_size
    have reached := (every_iff atRoot Node.rows p).mp all
    intro j before after
    change j < (w.1.push _).size at after
    rw [Array.size_push] at after
    by_cases last : j = w.1.size
    · subst j; exact reached.1
    exact ih g good ((push _).trans ext) (reached.2 w.2 (.head _)) j before
      (show j < w.1.size by omega)
  | branch c x y gc gx gy =>
    let a := emit label c g
    let b := emit label x a.1
    let d := emit label y b.1
    have atRoot : h[d.1.size]? = some (.branch a.2 b.2 d.2) := ext Array.getElem?_push_size
    have reached := (every_iff atRoot Node.rows p).mp all
    have ga : Closed a.1 := (generated label c g good).2.1
    have gb : Closed b.1 := (generated label x _ ga).2.1
    have dh : Extends d.1 h := (push _).trans ext
    have bh : Extends b.1 h := (generated label y _ gb).1.trans dh
    have ah : Extends a.1 h := (generated label x _ ga).1.trans bh
    intro j before after
    change j < (d.1.push _).size at after
    rw [Array.size_push] at after
    by_cases last : j = d.1.size
    · subst j; exact reached.1
    by_cases first : j < a.1.size
    · exact gc g good ah (reached.2 a.2 (.head _)) j before first
    by_cases second : j < b.1.size
    · exact gx a.1 ga bh (reached.2 b.2 (.tail _ (.head _))) j (Nat.le_of_not_lt first) second
    exact gy b.1 gb dh (reached.2 d.2 (.tail _ (.tail _ (.head _)))) j
      (Nat.le_of_not_lt second) (show j < d.1.size by omega)

/-- All generated vertices, including those inside the condition of an
unused branch, must discharge their input obligations. -/
theorem every_generated (label : Atom → Inference.Base) (e : Expr Atom) (p : Nat → Prop) :
    let (net,root) := generate label e
    Every (net.map Node.rows) root p ↔ ∀ j < net.size, p j := by
  dsimp only
  obtain ⟨ok,root⟩ := generate_ok label e
  constructor
  · exact fun all j lt =>
      covers label e p #[] _ (by simp [Closed]) (fun _ _ h => h) all j (Nat.zero_le _) lt
  · intro all j path
    apply all
    simpa using path.lt ok.rows (by simpa using root.lt)

variable (api : Interface n Op Atom) (Γ : List (Computation n))

def sourceAt : Option Node → Computation n
  | some (.lit b) => (.base b, emptyRow)
  | some (.var s) => Γ[s]?.getD (.bottom,emptyRow)
  | some (.ask k _) => (api.output k, fun o => o = Directed.raw k)
  | _ => (.bottom, emptyRow)

def Values (g : Net) (i : Nat) (v : Value n) :=
  Every (g.map Node.values) i fun j => Subtype Included (sourceAt api Γ g[j]?).1 v

def Rows (g : Net) (i : Nat) (r : Row n) :=
  Every (g.map Node.rows) i fun j => Included (sourceAt api Γ g[j]?).2 r

/-- Obligations concern only the proper inputs of branches and requests,
and the existence of captured slots. They do not mention the result. -/
def Check (g : Net) (i : Nat) : Prop :=
  match g[i]? with
  | some (.var s) => s < Γ.length
  | some (.ask k j) => Values api Γ g j (api.input k)
  | some (.branch c _ _) => Values api Γ g c (.base .bool)
  | _ => True

def Valid (g : Net) (i : Nat) := Every (g.map Node.rows) i (Check api Γ g)

def Solution (g : Net) (i : Nat) (c : Computation n) :=
  Valid api Γ g i ∧ Values api Γ g i c.1 ∧ Rows api Γ g i c.2

def bindings (Γ : List (Computation n)) : QualifiedJudgment.Bindings n Op :=
  Γ.map fun c : Computation n => RecursiveEffects.Binding.mono c

variable {api Γ} {j : Nat} {x y : Value n} {l r : Row n}

theorem Values.mono (h : Values api Γ g i x) (le : Subtype Included x y) :
    Values api Γ g i y := fun k path => .trans (h k path) le

theorem Rows.mono (h : Rows api Γ g i l) (le : Included l r) :
    Rows api Γ g i r := fun k path o hit => le o (h k path o hit)

private theorem empty_le (r : Row n) : Included emptyRow r := fun _ h => h.elim

private theorem slot (api : Interface n Op Atom) (Γ : List (Computation n)) (k : Nat)
    (c : Computation n) :
    OperationPackets.Typing api (bindings Γ) (.var k) c ↔
      k < Γ.length ∧ Subtype Included (sourceAt api Γ (some (.var k))).1 c.1 ∧
        Included (sourceAt api Γ (some (.var k))).2 c.2 := by
  constructor
  · intro h
    cases h with
    | var hit typed =>
      rw [bindings,List.getElem?_map] at hit
      obtain ⟨d,found,rfl⟩ := Option.map_eq_some_iff.mp hit
      cases typed with
      | mono le =>
        rw [sourceAt,found]
        exact ⟨(List.getElem?_eq_some_iff.mp found).choose,le⟩
  · rintro ⟨ok,le⟩
    rw [sourceAt,List.getElem?_eq_getElem ok] at le
    exact .var (by simp [bindings,ok]) (.mono le)

/-- Every solution of the generated constraints, including arbitrary
widenings, is an instance of the independent term judgment, and conversely. -/
theorem At.typing (M : Machine n Op Atom) (api : Interface n Op Atom) (Γ : List (Computation n))
    (atNode : At M.tag g i e) (c : Computation n) :
    OperationPackets.Typing api (bindings Γ) (e.term.erase M.tag) c ↔ Solution api Γ g i c := by
  induction atNode generalizing c with
  | lit eq =>
    simp [Expr.term,Term.erase,Solution,Valid,Values,Rows,every_iff eq,Check,eq,sourceAt,
      Node.rows,Node.values,empty_le]
    constructor
    · intro h; cases h with | lit le => exact le.1
    · exact fun h => .lit ⟨h,empty_le _⟩
  | var eq =>
    rw [Expr.term,Term.erase,slot]
    simp [Solution,Valid,Values,Rows,every_iff eq,Check,eq,Node.rows,Node.values]
  | @ask i j x k eq child ih =>
    rw [Expr.term,Term.erase]
    simp [Solution,Valid,Values,Rows,every_iff eq,eq,sourceAt,Node.rows,Node.values,Check]
    constructor
    · intro h
      cases h with
      | request payload le row =>
        obtain ⟨ok,bound,effects⟩ := (ih _).mp payload
        refine ⟨⟨bound,ok⟩,le,fun o hit => row o (.inr (.inl hit)),?_⟩
        exact effects.mono (fun o hit => row o (.inl hit))
    · rintro ⟨⟨bound,ok⟩,le,own,rest⟩
      apply RecursiveEffects.Typing.request ((ih (api.input k,c.2)).mpr ⟨ok,bound,rest⟩) le
      exact fun o hit => hit.elim id (fun p => p.elim (own o) (fun no => False.elim no))
  | @branch i a test b x d y eq _ _ _ hc hx hy =>
    rw [Expr.term,Term.erase]
    simp [Solution,Valid,Values,Rows,every_iff eq,eq,sourceAt,Node.rows,Node.values,Check,
      empty_le,StructuralBase.Subtype.bottom]
    constructor
    · intro h
      cases h with
      | branch guard yes no le =>
        obtain ⟨ok,bound,eg⟩ := (hc _).mp guard
        obtain ⟨ox,vx,ex⟩ := (hx _).mp yes
        obtain ⟨oy,vy,ey⟩ := (hy _).mp no
        have split := (StructuralBase.union_is_join _ _ _).mp le.1
        exact ⟨⟨bound,ok,ox,oy⟩,⟨vx.mono split.1,vy.mono split.2⟩,
          eg.mono (fun o h => le.2 o (.inl h)),
          ex.mono (fun o h => le.2 o (.inr (.inl h))),
          ey.mono (fun o h => le.2 o (.inr (.inr h)))⟩
    · rintro ⟨⟨bound,ok,ox,oy⟩,⟨vx,vy⟩,eg,ex,ey⟩
      apply RecursiveEffects.Typing.branch ((hc (.base .bool,c.2)).mpr ⟨ok,bound,eg⟩)
        ((hx c).mpr ⟨ox,vx,ex⟩) ((hy c).mpr ⟨oy,vy,ey⟩)
      exact ⟨.unionElim (.refl _) (.refl _),fun o h => h.elim id (fun p => p.elim id id)⟩

theorem typing (M : Machine n Op Atom) (api : Interface n Op Atom) (Γ : List (Computation n))
    (e : Expr Atom) (c : Computation n) :
    let p := generate M.tag e
    OperationPackets.Typing api (bindings Γ) (e.term.erase M.tag) c ↔ Solution api Γ p.1 p.2 c :=
  At.typing M api Γ (generate_ok M.tag e).2 c

end Yulang.UnifiedInference.SccProjection.Structural.Core.Source
