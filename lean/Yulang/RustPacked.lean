import Yulang.PackedDispatch
import Yulang.RustTranspose

/-!
# Executable update rule for the Rust port table

The program below is the only source of the four masks, of the tests for
a selected key and of the instructions run on each pop. `step_eq` and
`finishes_iff` use a list with the top at the head. The printer stores
the top at the end of a Rust `Vec`, as witnessed by `push_order`.
Rendering these primitives, Rust compilation and allocation are trusted.
The separate `TransportReplay` compares the observations after compilation.
-/
namespace Yulang.UnifiedInference.PackedDispatch.Rust

open SccProjection (Graph next)
open SccProjection.Packed (Word Buffer read emit pop Finishes)
open Fresh (Base)

/-- Offsets are taken from the same table for encoding and selection. -/
structure Lane where
  hit : Word
  excluded : Word

def wide : Lane := ⟨1,2⟩
def rational : Lane := ⟨4,8⟩

def Lane.mask (l : Lane) := l.hit ||| l.excluded

def Lane.test (l : Lane) (w : Word) : Bool := w &&& l.mask == l.hit

def Lane.put (l : Lane) (h e : Bool) :=
  (if h then l.hit else 0) ||| (if e then l.excluded else 0)

def decideKey (w : Word) : Option Base :=
  if wide.test w then some .float else if rational.test w then some .rat else none

theorem encode_eq : ∀ h e u v,
    wide.put h e ||| rational.put u v = pack ⟨h,e⟩ ⟨u,v⟩ := by decide +kernel

theorem key_eq : ∀ w, decideKey w = lookup w := by decide +kernel

theorem hit_eq : ∀ w, (w &&& (wide.hit ||| rational.hit) != 0) = hot w := by decide +kernel

inductive Value where
  | old | sent | joined

variable {width : Nat}

def Value.get (old msg : BitVec width) : Value → BitVec width
  | .old => old
  | .sent => msg
  | .joined => old ||| msg

inductive Command where
  | store (v : Value)
  | fanout (v : Value)
  | both (a b : Command)
  | changed (x y : Value) (body : Command)

def program := Command.changed .joined .old (.both (.store .joined) (.fanout .joined))

def Command.eval (g : Graph) (i : Nat) (old msg : BitVec width) : Command → Buffer width → Buffer width
  | .store v, s => {s with table := s.table.setIfInBounds i (v.get old msg)}
  | .fanout v, s => {s with stack := emit g i (v.get old msg) ++ s.stack}
  | .both a b, s => b.eval g i old msg (a.eval g i old msg s)
  | .changed x y body, s =>
    if x.get old msg = y.get old msg then s else body.eval g i old msg s

def step (g : Graph) (t : Array (BitVec width)) (i : Nat) (w : BitVec width) (xs : List (Nat × BitVec width)) :=
  program.eval g i (read t i) w ⟨t,xs⟩

theorem step_eq (g : Graph) (t : Array (BitVec width)) (i : Nat) (w : BitVec width) (xs : List (Nat × BitVec width)) :
    step g t i w xs = pop g t i w xs := rfl

theorem push_order (g : Graph) (i : Nat) (w : BitVec width) (xs : List (Nat × BitVec width)) :
    (xs.reverse ++ (next g i).map (·,w)).reverse = emit g i w ++ xs := by
  simp [emit]

inductive Run (g : Graph) : Buffer width → Nat → Buffer width → Prop where
  | empty {t : Array (BitVec width)} : Run g ⟨t,[]⟩ 0 ⟨t,[]⟩
  | next {t : Array (BitVec width)} {i k : Nat} {w : BitVec width} {xs : List (Nat × BitVec width)} {s : Buffer width} :
      Run g (step g t i w xs) k s → Run g ⟨t,(i,w)::xs⟩ (k+1) s

theorem Run.unique {g : Graph} {s a b : Buffer width} {m n : Nat}
    (h : Run g s m a) (other : Run g s n b) : n = m ∧ b = a := by
  induction h generalizing n b with
  | empty => cases other; exact ⟨rfl, rfl⟩
  | next _ ih =>
    cases other with
    | next h =>
      obtain ⟨rfl,rfl⟩ := ih h
      exact ⟨rfl,rfl⟩

/-- Check an exact number of pops, including unchanged visits. This is
shared by the probes at each word width. -/
def visit (g : Graph) : Nat → Buffer width → Option (Array (BitVec width))
  | 0,⟨table,[]⟩ => some table
  | p+1,⟨table,(i,w)::xs⟩ => visit g p (step g table i w xs)
  | _,_ => none

theorem visit_iff {g : Graph} {s : Buffer width} {p : Nat} {t : Array (BitVec width)} :
    visit g p s = some t ↔ Run g s p ⟨t,[]⟩ := by
  induction p generalizing s with
  | zero =>
    rcases s with ⟨table,_|_⟩
    · simp only [visit,Option.some.injEq]
      exact ⟨fun h => h ▸ .empty,fun h => by cases h; rfl⟩
    · constructor <;> intro h <;> cases h
  | succ p ih =>
    rcases s with ⟨table,_|⟨⟨i,w⟩,xs⟩⟩
    · constructor <;> intro h <;> cases h
    · rw [visit,ih]
      exact ⟨fun h => .next h,fun h => by cases h; assumption⟩

/-- Starting from the incoming edges of each port, the transposed
rows give the same table *and* pop count as the full outgoing lists. -/
theorem transposed_visit {g : Graph} (ok : SccProjection.Bounded g)
    {p : Nat} {s : Buffer width} {t : Array (BitVec width)} :
    visit ((SccProjection.CSR.Rust.run g).decode g.size) p s = some t ↔
      Run (SccProjection.Kosaraju.reverse g) s p ⟨t, []⟩ := by
  rw [SccProjection.CSR.Rust.exact ok, visit_iff]

theorem finishes_iff {g : Graph} {s t : Buffer width} {k : Nat} :
    Run g s k t ↔ Finishes g s k t := by
  constructor <;> intro h <;> induction h with
  | empty => exact .empty
  | next _ ih => exact .next ih

/-- End-to-end agreement for any completed loop, without supplying
a gas parameter to Rust. The second conjunct rules out vacuity. -/
theorem run_spec {g : Graph} (ok : SccProjection.Bounded g) (seed : Nat → BitVec width) :
    (∀ k t, Run g (SccProjection.Packed.initial g seed) k t →
      ∀ i b, (read t.table i).getLsbD b ↔ SccProjection.Packed.Has g seed i b) ∧
    (∃ k t, k ≤ g.size + width * SccProjection.Local.arcCount g ∧
      Run g (SccProjection.Packed.initial g seed) k t) := by
  open SccProjection.Packed in
    obtain ⟨n,bound,complete⟩ := linear ok seed
    refine ⟨?_,n,_,bound,finishes_iff.mpr complete⟩
    intro k t h i b
    have done := (finishes_iff.mp h).exact
    rw [← done.2 _ (Nat.le_refl _)]
    exact ((begin_run g seed).execute ok k).complete (by rw [done.2 _ (Nat.le_refl _)];exact done.1)

private def Value.rust : Value → String
  | .old => "old"
  | .sent => "sent"
  | .joined => "joined"

def Command.rust (pad : String) : Command → String
  | .store v => pad ++ "table[i] = " ++ v.rust ++ ";\n"
  | .fanout v => pad ++ "for &j in &after[i] {\n" ++
      pad ++ "    stack.push((j, " ++ v.rust ++ "));\n" ++ pad ++ "}\n"
  | .both a b => a.rust pad ++ b.rust pad
  | .changed x y body => pad ++ "if " ++ x.rust ++ " != " ++ y.rust ++ " {\n" ++
      body.rust (pad ++ "    ") ++ pad ++ "}\n"

private def Lane.guard (l : Lane) :=
  "self.0 & " ++ toString l.mask.toNat ++ " == " ++ toString l.hit.toNat

private def Lane.contribute (l : Lane) (h e : String) :=
  "u8::from(" ++ h ++ ") * " ++ toString l.hit.toNat ++ " | u8::from(" ++ e ++
    ") * " ++ toString l.excluded.toNat

def source : String :=
  "// Generated by lean/RunRustPacked.lean. See PackedDispatch.Rust.run_spec.\n" ++
  "use super::*;\n\n" ++
  "#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]\n" ++
  "pub(in super::super) struct Flags(pub(super) u8);\n\n" ++
  "impl Flags {\n" ++
  "    pub(super) fn pack(w: bool, no_w: bool, r: bool, no_r: bool) -> Self {\n" ++
  "        let wide = " ++ wide.contribute "w" "no_w" ++ ";\n" ++
  "        let rational = " ++ rational.contribute "r" "no_r" ++ ";\n" ++
  "        Self(wide | rational)\n" ++
  "    }\n\n" ++
  "    pub(super) fn add(self, other: Self) -> Self {\n" ++
  "        Self(self.0 | other.0)\n" ++
  "    }\n\n" ++
  "    pub(super) fn has_hit(self) -> bool {\n" ++
  "        self.0 & " ++ toString (wide.hit ||| rational.hit).toNat ++ " != 0\n" ++
  "    }\n\n" ++
  "    pub(super) fn key(self) -> Option<Base> {\n" ++
  "        if " ++ wide.guard ++ " {\n" ++
  "            Some(Base::Float)\n" ++
  "        } else if " ++ rational.guard ++ " {\n" ++
  "            Some(Base::Rat)\n" ++
  "        } else {\n" ++
  "            None\n" ++
  "        }\n" ++
  "    }\n" ++
  "}\n\n" ++
  "impl Table {\n" ++
  "    pub(super) fn propagate(after: &Successors, bounds: impl Fn(Id) -> Flags) -> Self {\n" ++
  "        let mut table = vec![Flags::default(); after.len()];\n" ++
  "        let mut stack = Vec::new();\n" ++
  "        for i in 0..after.len() {\n" ++
  "            let seed = bounds(i);\n" ++
  "            if seed.0 != 0 {\n" ++
  "                stack.push((i, seed));\n" ++
  "            }\n" ++
  "        }\n" ++
  "        while let Some((i, sent)) = stack.pop() {\n" ++
  "            let old = table[i];\n" ++
  "            let joined = old.add(sent);\n" ++
  program.rust "            " ++
  "        }\n" ++
  "        Self(table)\n" ++
  "    }\n" ++
  "}\n"

end Yulang.UnifiedInference.PackedDispatch.Rust
