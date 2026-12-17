import Yulang.JumpFrames

/-!
# From the original instructions to an executable scalar tape

The input is an instruction array, including literals, local/cell
addresses, operator operands and call slots. No layout, correspondence
of labels or decision at a call is supplied by the caller.
-/

namespace Yulang.Jump.VM
open Fresh.Interval.UnionFlow (Value)
open Fresh.WordMachine (Word)

inductive Instr where
  | get (x : Source Value)
  | binary (op : Binary)
  | unary (op : Unary)
  | invoke (slot : Nat)
  | jump (d : Nat)
  | test (d : Nat)
  | ret

def Instr.control : Instr → Op
  | .get _ => .get
  | .binary _ => .binary
  | .unary _ => .other
  | .invoke _ => .invoke
  | .jump d => .jump d
  | .test d => .test d
  | .ret => .ret

def Instr.single (returns : Unit → Bool) : Instr → Command Value
  | .get x => .get x
  | .binary op => .binary op
  | .unary op => .unary op
  | .invoke slot => .invoke slot (returns ())
  | .jump d => .jump d
  | .test d => .test d
  | .ret => .ret

/-- Reference implementation of vm::returns. The bound is on this
probe alone, with no deductions from the program's call depth. -/
def follow (c : Code) : Nat → Nat → Bool
  | 0, _ => false
  | fuel+1, i =>
    match c[i]? with
    | some (.jump d) => follow c fuel d
    | some .ret => true
    | _ => false

theorem follow_eq {c : Code} {i n b} (h : Chase c i n b) (fuel : Nat) (enough : n ≤ fuel) :
    follow c fuel i = b := by
  induction h generalizing fuel with
  | @done i op e no =>
    cases fuel with
    | zero => omega
    | succ k => rw [follow,e]; cases op <;> first | rfl | exact False.elim (no _ rfl)
  | hop e _ ih =>
    cases fuel with
    | zero => omega
    | succ k => rw [follow,e]; exact ih k (by omega)

abbrev Body := Array Instr
namespace Body

def code (a : Body) : Code := a.map Instr.control

/-- Both branches are forward and each non-return has a valid
successor. No restriction on how test conditions or callees behave. -/
structure Good (a : Body) : Prop where
  ok : Forward (code a)
  first : 0 < a.size
  last : ∀ p, p < a.size → (code a)[p]? ≠ some .ret → p+1 < a.size

def sites (a : Body) : Table := ((index (code a)).map Prod.fst).getD #[]

def aligned (a : Body) (p : Nat) := p < a.size ∧ p ∈ heads (code a) (sites a)
def addr (a : Body) := offset (code a) (sites a)
def combine (a : Body) := fused (code a) (sites a)
def afterPC (a : Body) := next (code a) (sites a)

def raw (a : Body) (p : Nat) : Command Value :=
  (a[p]?.getD .ret).single (fun _ => follow (code a) a.size (p+1))

/-- Accessors are used only after the control projection has tested
all three instruction tags. -/
def operand (a : Body) (p : Nat) :=
  match a[p]? with
  | some (.get x) => x
  | _ => Source.literal (Value.bit false)

def operation (a : Body) (p : Nat) :=
  match a[p]? with
  | some (.binary op) => op
  | _ => Binary.prim .add

def bundle (a : Body) (p : Nat) (returns : Unit → Bool) : Command Value :=
  if combine a p then
    .pair (operand a p) (operand a (p+1)) (operation a (p+2))
  else (a[p]?.getD .ret).single returns

def group (a : Body) (p : Nat) : Command Value :=
  bundle a p (fun _ => follow (code a) a.size (p+1))

def compileAt (a : Body) (p : Nat) : Command Word :=
  (bundle a p (fun _ => tail (sites a) (p+1))).translate (addr a)

def prepare (a : Body) : Array (Command Word) :=
  ((heads (code a) (sites a)).map (compileAt a)).toArray

variable {a : Body} {p : Nat}

theorem Good.accept (ok : Good a) : ∃ k, index (code a) = some (sites a,k) := by
  obtain ⟨⟨t,k⟩,h⟩ := accepted_iff.mpr ok.ok
  exact ⟨k,by simp [sites,h]⟩

theorem Good.start (ok : Good a) : aligned a 0 ∧ addr a 0 = 0 := by
  have h := entry (t := sites a) (c := code a) (by simpa [code] using ok.first)
  exact ⟨⟨ok.first,h.1⟩,h.2⟩

theorem Good.destination (ok : Good a) {d} (e : Edge (code a) p d) : aligned a d := by
  obtain ⟨_,h⟩ := ok.accept
  exact ⟨by simpa [code] using (ok.ok p d e).2,Jump.destination h e⟩

theorem fusion (ok : Good a) (f : combine a p = true) :
    a[p]? = some (.get (operand a p)) ∧ a[p+1]? = some (.get (operand a (p+1))) ∧
    a[p+2]? = some (.binary (operation a (p+2))) := by
  obtain ⟨_,h⟩ := ok.accept
  obtain ⟨e₀,e₁,e₂,_⟩ := (fused_iff h).mp f
  have get {i : Nat} (e : (code a)[i]? = some .get) : a[i]? = some (.get (operand a i)) := by
    simp only [code,Array.getElem?_map] at e
    obtain ⟨op,h',he⟩ := Option.map_eq_some_iff.mp e
    cases op <;> simp [Instr.control] at he
    simp [operand,h']
  refine ⟨get e₀,get e₁,?_⟩
  simp only [code,Array.getElem?_map] at e₂
  obtain ⟨op,h',he⟩ := Option.map_eq_some_iff.mp e₂
  cases op <;> simp [Instr.control] at he
  simp [operation,h']

theorem sequential (ok : Good a) (hp : aligned a p) (ne : (code a)[p]? ≠ some .ret) :
    aligned a (afterPC a p) ∧ addr a (afterPC a p) = addr a p + 1 := by
  have hn : afterPC a p < a.size := by
    unfold afterPC next
    split
    · rename_i f
      obtain ⟨_,h⟩ := ok.accept
      have e := ((fused_iff h).mp f).2.2.1
      apply ok.last (p+2)
      · simpa [code] using (Array.getElem?_eq_some_iff.mp e).choose
      · simp [e]
    · exact ok.last _ hp.1 ne
  have hs := fallthrough hp.2 (by simpa [afterPC,code] using hn)
  exact ⟨⟨hn,hs.1⟩,hs.2⟩

theorem command_ready (ok : Good a) (hp : aligned a p) :
    (group a p).Ready (aligned a) (afterPC a p) := by
  rw [group,bundle]
  split
  · rename_i f
    obtain ⟨_,h⟩ := ok.accept
    exact (sequential ok hp (by simp [((fused_iff h).mp f).1])).1
  have e := Array.getElem?_eq_getElem hp.1
  rw [e,Option.getD_some]
  cases he : a[p]'hp.1 with
  | ret => trivial
  | jump d => exact ok.destination (p := p) (.inl (by simp [code,e,he,Instr.control]))
  | test d =>
    exact ⟨(sequential ok hp (by simp [code,e,he,Instr.control])).1,
      ok.destination (p := p) (.inr (by simp [code,e,he,Instr.control]))⟩
  | _ => exact (sequential ok hp (by simp [code,e,he,Instr.control])).1

theorem fetch (ok : Good a) (hp : aligned a p) :
    (prepare a)[addr a p]? = some ((group a p).translate (addr a)) := by
  have hlt := List.idxOf_lt_length_iff.mpr hp.2
  simp only [prepare,addr,offset,List.getElem?_toArray,List.getElem?_map,
    List.getElem?_eq_getElem hlt,List.getElem_idxOf hlt,Option.map_some]
  suffices compileAt a p = (group a p).translate (addr a) by rw [this]; rfl
  unfold compileAt group bundle
  split; · rfl
  have e := Array.getElem?_eq_getElem hp.1
  rw [e,Option.getD_some]
  cases he : a[p]'hp.1 with
  | invoke slot =>
    have n := ok.last p hp.1 (by simp [code,e,he,Instr.control])
    obtain ⟨_,h⟩ := ok.accept
    obtain ⟨cost,path,le,_⟩ := agrees h (i := p+1) (by simpa [code] using n)
    have bound : cost ≤ a.size := by simp [code] at le; omega
    simp [Instr.single,follow_eq path a.size bound]
  | _ => rfl

end Body
end Yulang.Jump.VM
