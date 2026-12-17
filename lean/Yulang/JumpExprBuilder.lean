import Yulang.JumpExpr

/-!
# Linear generation of the original instruction and call lists

The specification appends lists and inspects their lengths. This can
copy an operand's whole output at each node of a long chain. Instead,
cache both widths in a builder and prepend to a continuation. The first
pass combines builders in constant work per syntax node. The second
pass applies each component once and emits by cons. Counts below charge
list cells, with scalar operands and natural addresses taken as atomic.
-/

namespace Yulang.Jump.VM.Expr

structure Builder where
  width : Nat
  slots : Nat
  fill : Nat → Nat → Block → Block

namespace Builder

def seq (a b : Builder) : Builder :=
  ⟨a.width+b.width,a.slots+b.slots,fun p j tail =>
     a.fill p j (b.fill (p+a.width) (j+a.slots) tail)⟩

def one (f : Nat → Instr) : Builder :=
  ⟨1,0,fun p _ tail => ⟨f p::tail.ops,tail.targets⟩⟩

def invoke (target : Nat) : Builder :=
  ⟨1,1,fun _ j tail => ⟨.invoke j::tail.ops,target::tail.targets⟩⟩

def build : Term → Builder
  | .literal v => one fun _ => .get (.literal v)
  | .slot i => one fun _ => .get (.local i)
  | .cell i => one fun _ => .get (.cell i)
  | .unary f x => (build x).seq (one fun _ => .unary f)
  | .binary f x y => (build x).seq ((build y).seq (one fun _ => .binary f))
  | .call t x => (build x).seq (invoke t)
  | .branch t x y =>
    let a := build t
    let b := build x
    let c := build y
    let guard := one fun p => .test (p+1+b.width+1)
    let jump := one fun p => .jump (p+1+c.width)
    a.seq (guard.seq (b.seq (jump.seq c)))

def buildChain : Chain → Builder
  | .result e => (build e).seq (one fun _ => .ret)
  | .bind e rest => (build e).seq (buildChain rest)

def body (e : Chain) := (buildChain e).fill 0 0 ⟨[],[]⟩

def Emits (a : Builder) (p j : Nat) (b : Block) :=
  a.width = b.ops.length ∧ a.slots = b.targets.length ∧
    ∀ r, a.fill p j r = b.seq r

private theorem single (p j : Nat) (f : Nat → Instr) : Emits (one f) p j (op (f p)) :=
  ⟨rfl,rfl,fun _ => rfl⟩

private theorem Emits.combine {a b : Builder} {p j : Nat} {x y : Block}
    (h : Emits a p j x) (k : Emits b (x.stop p) (x.next j) y) :
    Emits (a.seq b) p j (x.seq y) := by
  unfold Emits
  simp only [seq,Block.seq,List.length_append,h.1,h.2.1,k.1,k.2.1,h.2.2,true_and]
  intro r
  rw [show b.fill (p+x.ops.length) (j+x.targets.length) r = y.seq r from k.2.2 r]
  simp [Block.seq]

theorem emits (e : Term) (p j : Nat) : Emits (build e) p j (compile e p j) := by
  induction e generalizing p j with
  | literal | slot | cell => exact ⟨rfl,rfl,fun _ => rfl⟩
  | unary f x ih =>
    exact (ih p j).combine ⟨rfl,rfl,fun _ => rfl⟩
  | binary f x y left right =>
    exact (left p j).combine ((right _ _).combine ⟨rfl,rfl,fun _ => rfl⟩)
  | call t x ih =>
    exact (ih p j).combine ⟨rfl,rfl,fun _ => rfl⟩
  | branch t x y gate left right =>
    simp only [build,compile]
    apply (gate p j).combine
    have h := left ((compile t p j).stop p+1) ((compile t p j).next j)
    let n := (compile x ((compile t p j).stop p+1) ((compile t p j).next j)).stop
      ((compile t p j).stop p+1) + 1
    have k := right n ((compile x ((compile t p j).stop p+1) ((compile t p j).next j)).next
      ((compile t p j).next j))
    apply Emits.combine
    · have guard := single ((compile t p j).stop p) ((compile t p j).next j)
        (fun q => .test (q+1+(build x).width+1))
      rw [h.1] at guard ⊢
      exact guard
    apply h.combine
    apply Emits.combine
    · rw [k.1]
      exact ⟨rfl,rfl,fun _ => rfl⟩
    exact k

theorem emits_chain (e : Chain) (p j : Nat) :
    Emits (buildChain e) p j (e.compileAt p j) := by
  induction e generalizing p j with
  | result x => exact (emits x p j).combine ⟨rfl,rfl,fun _ => rfl⟩
  | bind x rest ih => exact (emits x p j).combine (ih _ _)

theorem exact_body (e : Chain) : body e = Expr.body e := by
  simpa [body,Expr.body,Block.seq] using (emits_chain e 0 0).2.2 ⟨[],[]⟩

def nodes : Term → Nat
  | .literal _ | .cell _ | .slot _ => 1
  | .unary _ x | .call _ x => nodes x + 1
  | .binary _ x y => nodes x + nodes y + 1
  | .branch t x y => nodes t + nodes x + nodes y + 1

theorem widths (e : Term) :
    nodes e ≤ (build e).width ∧ (build e).width + (build e).slots ≤ 2 * nodes e := by
  induction e <;> simp only [build,one,invoke,seq,nodes] <;> omega

def volume : Chain → Nat
  | .result x => nodes x
  | .bind x rest => nodes x + volume rest

theorem size (e : Chain) :
    volume e + 1 ≤ (body e).ops.length ∧
    (body e).ops.length + (body e).targets.length ≤ 2 * volume e + 1 := by
  have bound : volume e + 1 ≤ (buildChain e).width ∧
      (buildChain e).width + (buildChain e).slots ≤ 2 * volume e + 1 := by
    induction e with
    | result x => have := widths x; simp only [buildChain,seq,one,volume]; omega
    | bind x _ ih => have := widths x; simp only [buildChain,seq,volume]; omega
  obtain ⟨ops,targets,_⟩ := emits_chain e 0 0
  rw [exact_body,Expr.body,← ops,← targets]
  exact bound

def check := checkWith body

theorem check_eq : check = Expr.check := by
  unfold check Expr.check
  rw [funext exact_body]

end Builder

end Yulang.Jump.VM.Expr
