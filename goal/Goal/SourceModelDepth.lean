import Goal.MixedForm
import Goal.GroundCheck

set_option warningAsError true
set_option autoImplicit false

namespace Yulang.Goal.SourceModelDepth

open Lexical SharedMono CastExtension GroundCheck

def root : Env := ⟨[],[]⟩

def tree {α : Type} {p : Polarity} : Nat → Ty α p
  | 0 => .unit
  | n+1 => .record (.cons 0 (tree n) .nil)

def nest : Nat → Expr
  | 0 => .lit .unit
  | n+1 => .record [(0,nest n)]

def read : Nat → Expr → Expr
  | 0,e => e
  | n+1,e => .field (read n e) 0

def seed (n : Nat) : Expr := .app (.lam (.var 0)) (nest n)

def program (n : Nat) : Expr := read n (seed n)

def probe : Nat → Probe → Probe
  | 0,q => q
  | n+1,q => .field 0 (probe n q)

def chain : Nat → Demand → Demand
  | 0,d => d
  | n+1,d => .record (.cons 0 (chain n d) .nil)

theorem tree_count {α : Type} {p : Polarity} (n : Nat) :
    nodeCount (tree (α := α) (p := p) n) = 3*n+1 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [tree,nodeCount,fieldCount,ih]; omega

theorem tree_subst {α β : Type} {p : Polarity} (n : Nat)
    (a : (k : Polarity) → α → Ty β k) :
    (tree (p := p) n).subst a = tree n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [tree,Ty.subst,RecordTy.subst,ih]

private theorem one_record (t : MonoTy) (d : Demand) (good : Accepts CastTable.empty t d) :
    Accepts CastTable.empty (.record (.cons 0 t .nil)) (.record (.cons 0 d .nil)) := by
  intro k q h
  cases q <;> try (cases k <;> exact h)
  case field l payload =>
    rw [holds_field] at h ⊢
    by_cases key : 0=l
    · subst l
      simpa [fieldAt] using (good k payload (by simpa [fieldAt] using h))
    · simp [fieldAt,key] at h

private theorem chain_lifts (t : MonoTy) (k : Nat) (d : Demand) :
    Accepts CastTable.empty t (chain k (.record (.cons 0 d .nil))) →
      Accepts CastTable.empty t (chain (k+1) d) := by
  have eq : chain k (.record (.cons 0 d .nil)) = chain (k+1) d := by
    induction k with
    | zero => rfl
    | succ k ih => simp [chain,ih]
  rw [eq]
  exact id

theorem probe_present (n : Nat) : (probe n .trivial).holdsAt CastTable.empty 0 (chain n .any) := by
  induction n with
  | zero => trivial
  | succ n ih =>
    rw [probe,chain,holds_field]
    exact ⟨_,rfl,ih⟩

theorem input_misses (n : Nat) : ¬ (probe n .int).holdsAt CastTable.empty 0 (tree n : MonoTy) := by
  induction n with
  | zero => simp [probe,tree,Probe.holdsAt,Probe.step,CastTable.empty]
  | succ n ih => simpa [probe,tree,holds_field,fieldAt] using ih

private theorem proper_field_cost {fields : RecordTy Empty .producer} (l : Nat) (t : MonoTy)
    (seen : fieldAt fields l = some t) : nodeCount t+2 ≤ fieldCount fields := by
  revert l t
  apply RecordTy.rec (motive_1 := fun _ _ => True)
    (motive_2 := fun p fs => match p with
      | .producer => ∀ l t, fieldAt fs l = some t → nodeCount t+2 ≤ fieldCount fs
      | .demand => True) (t := fields)
  all_goals try (intros; exact True.intro)
  case nil => intro p; cases p <;> first | exact True.intro | (intro l t h; simp [fieldAt] at h)
  case cons =>
    intro p label value rest _ ih
    cases p with
    | demand => exact True.intro
    | producer =>
      intro l t seen
      by_cases equal : label=l
      · have same : value=t := by simpa [fieldAt,equal] using seen
        subst t
        have top : 1 ≤ fieldCount rest := by cases rest <;> simp [fieldCount] <;> omega
        simp [fieldCount]
        omega
      · have tail := ih l t (by simpa [fieldAt,equal] using seen)
        simp [fieldCount]
        omega

/-- Stable positive and negative observations along the same path force
one concrete finite record spine; a bottom segment cannot fake it. -/
theorem path_size (t : MonoTy) (n : Nat)
    (yes : (probe n .trivial).holdsAt CastTable.empty 0 t)
    (no : ¬ (probe n .int).holdsAt CastTable.empty 0 t) :
    3*n+1 ≤ nodeCount t := by
  have go (m : Nat) : ∀ (v : MonoTy), nodeCount v = m → ∀ k,
      (probe k .trivial).holdsAt CastTable.empty 0 v →
      ¬ (probe k .int).holdsAt CastTable.empty 0 v → 3*k+1 ≤ nodeCount v :=
    Nat.strongRecOn m (fun cur ih v size k sees absent => by
      cases k with
      | zero => cases v <;> simp [nodeCount] <;> omega
      | succ k =>
        cases v with
        | param a => exact nomatch a
        | never => exact False.elim (absent (FunctionOrder.neverProbe _ _ _))
        | record fields =>
          obtain ⟨payload,atLabel,there⟩ := (holds_field _ _ _ _ _).mp sees
          have cost := proper_field_cost 0 payload atLabel
          have lt : nodeCount payload < cur := by simp [nodeCount] at size; omega
          have miss : ¬ (probe k .int).holdsAt CastTable.empty 0 payload :=
            fun bad => absent ((holds_field _ _ _ _ _).mpr ⟨payload,atLabel,bad⟩)
          have down := ih _ lt payload rfl k there miss
          simp [nodeCount]
          omega
        | union a b =>
          classical
          have both : (probe (k+1) .trivial).holdsAt CastTable.empty 0 a ∧
              (probe (k+1) .trivial).holdsAt CastTable.empty 0 b := sees
          have one : ¬ (probe (k+1) .int).holdsAt CastTable.empty 0 a ∨
              ¬ (probe (k+1) .int).holdsAt CastTable.empty 0 b := by
            by_cases present : (probe (k+1) .int).holdsAt CastTable.empty 0 a
            · exact Or.inr (fun h => absent ⟨present,h⟩)
            · exact Or.inl present
          simp [nodeCount] at size ⊢
          rcases one with l | r
          · have down := ih (nodeCount a) (by omega) a rfl (k+1) both.1 l
            omega
          · have down := ih (nodeCount b) (by omega) b rfl (k+1) both.2 r
            omega
        | _ => simp [probe,Probe.holdsAt,Probe.step] at sees)
  exact go (nodeCount t) t rfl n yes no

theorem nest_emits {N : Nat} (bank start n : Nat) :
    MixedMono.emit root bank [] start (nest n) = some (⟨tree n,[],[]⟩ : Packet N) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp [nest,MixedMono.emit,MixedMono.emitRows,ih,rowNil,rowCons,RowPacket.asValue,tree]

/-- Read back projection constraints from the actual emitter, preserving
their common receiver and composing demands one field at a time. -/
theorem projection_readback {N : Nat} (bank n start : Nat) (term : Expr) (packet : Packet N)
    (output : MixedMono.emit root bank [] start (read n term) = some packet)
    (a : Assignment N) (held : BoundModel a packet.bounds) (need : Demand)
    (tail : Accepts CastTable.empty (packet.body.subst a) need) :
    ∃ inner, MixedMono.emit root bank [] (start+n) term = some inner ∧
      BoundModel a inner.bounds ∧ Accepts CastTable.empty (inner.body.subst a) (chain n need) := by
  induction n generalizing start packet need with
  | zero => exact ⟨packet,output,held,tail⟩
  | succ n ih =>
    by_cases room : start<N
    · cases earlier : MixedMono.emit (n := N) root bank [] (start+1) (read n term) with
      | none => simp [read,MixedMono.emit,room,earlier] at output
      | some prior =>
        simp [read,MixedMono.emit,room,earlier] at output
        subst packet
        let key : Fin N := ⟨start,room⟩
        have below : Subtype (prior.body.subst a) (.record (.cons 0 (a .producer key) .nil)) :=
          held _ List.mem_cons_self
        have coercion : Accepts CastTable.empty (prior.body.subst a) (.record (.cons 0 need .nil)) :=
          below CastTable.empty _ (one_record _ _ tail)
        obtain ⟨inner,raw,bounds,checks⟩ := ih (start+1) prior earlier
          (fun b h => held b (List.mem_cons_of_mem _ h)) (.record (.cons 0 need .nil)) coercion
        exact ⟨inner,by simpa [Nat.add_assoc,Nat.add_comm 1 n] using raw,
          bounds,chain_lifts _ n need checks⟩
    · simp [read,MixedMono.emit,room] at output

private theorem nest_safe (n : Nat) : MixedMono.tailInput [] (nest n) = false := by cases n <;> rfl

private theorem nest_is_not_input {N : Nat} (n : Nat) :
    MixedMono.demandRoot ([] : List (MixedMono.Frame N)) (nest n) = none := by cases n <;> rfl

theorem seed_forces_large_slot {N : Nat} (bank start n : Nat) (inner : Packet N)
    (actual : MixedMono.emit root bank [] start (seed n) = some inner)
    (a : Assignment N) (coherent : Intro.Compatible a) (bounds : BoundModel a inner.bounds)
    (deep : Accepts CastTable.empty (inner.body.subst a) (chain n .any)) :
    ∃ i, 3*n+1 ≤ nodeCount (a .producer i) := by
  by_cases outer : start+1<N
  · by_cases inside : start+2<N
    · let input : Fin N := ⟨start,by omega⟩
      let output : Fin N := ⟨start+1,outer⟩
      let key : Fin N := ⟨start+2,inside⟩
      have emitted : inner = ⟨.param output,
          [.subtype (.arrow (.param key) (.param key)) (.arrow (.param input) (.param output)),
           .accepts (tree n) (.param input)],[]⟩ := by
        simp [seed,MixedMono.emit,outer,inside,MixedMono.pushInput,
          nest_is_not_input,nest_safe,call,here,Lexical.outer,meet,
          nest_emits] at actual
        exact actual.symm
      subst inner
      have callee : Subtype (.arrow (a .demand key) (a .producer key))
          (.arrow (a .demand input) (a .producer output)) := bounds _ List.mem_cons_self
      have arg : Accepts CastTable.empty (tree n : MonoTy) (a .demand input) := by
        have h := bounds (.accepts (tree n) (.param input)) (List.mem_cons_of_mem _ List.mem_cons_self)
        change Accepts CastTable.empty ((tree (α := Fin N) n).subst a) (a .demand input) at h
        simpa only [tree_subst] using h
      have seat := FunctionOrder.sub_arrow_accepts_argument callee arg
      have producer := FunctionOrder.sub_arrow_result callee CastTable.empty (chain n .any) deep
      have positive := producer 0 (probe n .trivial) (probe_present n)
      have negative : ¬ (probe n .int).holdsAt CastTable.empty 0 (a .producer key) := by
        intro observation
        exact input_misses n (seat 0 (probe n .int) (coherent key _ _ _ observation))
      exact ⟨key,path_size _ n positive negative⟩
    · simp [seed,MixedMono.emit,outer,inside,MixedMono.pushInput] at actual
  · simp [seed,MixedMono.emit,outer] at actual

/-- Unlike a synthetic string of constraints, these are the constraints
emitted from an ordinary record-projection source term. Any finite model
of the emitted packet uses a type of size at least 3*n+1. -/
theorem source_packet_needs_size {N : Nat} (bank n : Nat) (packet : Packet N)
    (built : MixedMono.emit root bank [] 0 (program n) = some packet)
    (a : Assignment N) (coherent : Intro.Compatible a) (bounds : BoundModel a packet.bounds) :
    ∃ slot, 3*n+1 ≤ nodeCount (a .producer slot) := by
  obtain ⟨inner,actual,innerBounds,deep⟩ :=
    projection_readback bank n 0 (seed n) packet built a bounds .any (FunctionOrder.acceptsAny _ _)
  exact seed_forces_large_slot bank (0+n) n inner actual a coherent innerBounds deep

private theorem tree_probes (c : CastTable) (k n : Nat) (q : Probe) :
    q.holdsAt c k (tree n : MonoTy) ↔ q.holdsAt c k (tree n : Demand) := by
  induction n generalizing q with
  | zero => cases k <;> cases q <;> rfl
  | succ n ih =>
    cases q <;> try (cases k <;> rfl)
    case field l q =>
      change (Probe.field l q).holdsAt c k (.record (.cons 0 (tree n : MonoTy) .nil)) ↔
        (Probe.field l q).holdsAt c k (.record (.cons 0 (tree n : Demand) .nil))
      rw [holds_field,holds_field]
      by_cases known : 0=l
      · subst l
        simpa [fieldAt] using ih q
      · simp [fieldAt,known]

private theorem nest_typed (ctx : List Binding) (n : Nat) :
    LocalTyping root.enums ctx (nest n) (tree n : MonoTy) := by
  induction n with
  | zero => exact LocalTyping.lit
  | succ n ih => exact LocalTyping.record (.cons ih .nil)

private theorem seed_typed (n : Nat) : Typing root (seed n) (tree n : MonoTy) :=
  LocalTyping.app
    (LocalTyping.lam (LocalTyping.var rfl
      (BindingTyping.parameter (fun c k q h => (tree_probes c k n q).mp h))))
    (LocalTyping.check (nest_typed _ n) (fun k q h => (tree_probes CastTable.empty k n q).mpr h))

private theorem read_typed (d n : Nat) (e : Expr) (typed : Typing root e (tree (d+n) : MonoTy)) :
    Typing root (read d e) (tree n : MonoTy) := by
  induction d generalizing n with
  | zero => simpa only [Nat.zero_add,read] using typed
  | succ d ih =>
    have atInner : Typing root (read d e) (tree (n+1) : MonoTy) :=
      ih (n+1) (by simpa only [Nat.succ_add, Nat.add_succ] using typed)
    exact LocalTyping.field atInner

theorem program_typed (n : Nat) : Typing root (program n) .unit :=
  read_typed n 0 (seed n) (seed_typed n)

private theorem nest_plain (n : Nat) : MixedMono.Plain root [] (nest n) := by
  induction n with
  | zero => exact True.intro
  | succ n ih => exact ⟨ih,True.intro⟩

private theorem read_plain (n : Nat) (e : Expr) (base : MixedMono.Plain root [] e) :
    MixedMono.Plain root [] (read n e) := by
  induction n with
  | zero => exact base
  | succ n ih => exact ih

private theorem program_plain (n : Nat) : MixedMono.Plain root [] (program n) :=
  read_plain n (seed n) ⟨(show 0<1 from Nat.zero_lt_succ 0),Or.inr ⟨nest_safe n,nest_plain n⟩⟩

/-- This lower bound is nonvacuous for every depth, for the actual slot
budget and the actual emitter. A finite candidate is guaranteed by the
source-model coverage theorem, independently of proposal search. -/
theorem program_packet_has_model (n : Nat) :
    let bank := MixedMono.bank root (program n)
    let N := MixedMono.bodyWidth root (program n)
    ∃ packet : Packet N, MixedMono.emit root bank [] 0 (program n) = some packet ∧
      ∃ a : Assignment N, Intro.Compatible a ∧ BoundModel a packet.bounds := by
  obtain ⟨packet,built⟩ := MixedMono.source_has_packet root (program n) (program_plain n)
  refine ⟨packet,built,?_⟩
  let base : Assignment (MixedMono.bodyWidth root (program n)) := fun _ _ => .any
  have stable : MixedMono.FrameStability [] base 0 := by
    intro _ _ _ _ _ absent; simp at absent
  obtain ⟨a,model,_⟩ := MixedMono.covers (MixedMono.bank root (program n))
    (MixedMono.bodyWidth root (program n)) (MixedMono.bankEnough root (program n))
    (program_typed n) [] [] base 0 0 packet .base (Nat.le_refl _) Intro.anyCompatible
    stable built True.intro
  exact ⟨a,model.compatible,model.bounds⟩

def canonical (depth : Nat) {N : Nat} : Assignment N :=
  fun _ key => tree (min key.val depth)

theorem canonical_coherent (depth N : Nat) : Intro.Compatible (canonical depth (N := N)) := by
  intro i casts k q h
  exact (tree_probes casts k (min i.val depth) q).mp h

theorem canonical_size (depth N : Nat) (p : Polarity) (i : Fin N) :
    nodeCount (canonical depth p i) ≤ 3*depth+1 := by
  change nodeCount (tree (p := p) (min i.val depth)) ≤ _
  rw [tree_count]
  have h := Nat.min_le_right i.val depth
  omega

private theorem canonical_seed {N : Nat} (bank depth : Nat) (packet : Packet N)
    (built : MixedMono.emit root bank [] depth (seed depth) = some packet) :
    BoundModel (canonical depth) packet.bounds ∧ packet.body.subst (canonical depth) = (tree depth : MonoTy) := by
  by_cases room : depth+1<N
  · by_cases inside : depth+2<N
    · let input : Fin N := ⟨depth,by omega⟩
      let out : Fin N := ⟨depth+1,room⟩
      let identity : Fin N := ⟨depth+2,inside⟩
      have emitted : packet = ⟨.param out,
          [.subtype (.arrow (.param identity) (.param identity)) (.arrow (.param input) (.param out)),
            .accepts (tree depth) (.param input)],[]⟩ := by
        simp [seed,MixedMono.emit,room,inside,MixedMono.pushInput,
          nest_is_not_input,nest_safe,call,here,Lexical.outer,meet,nest_emits] at built
        exact built.symm
      subst packet
      have aIn (p : Polarity) : canonical depth p input = tree depth := by simp [canonical,input]
      have aOut (p : Polarity) : canonical depth p out = tree depth := by
        simp [canonical,out,Nat.min_eq_right (show depth≤depth+1 by omega)]
      have aId (p : Polarity) : canonical depth p identity = tree depth := by
        simp [canonical,identity,Nat.min_eq_right (show depth≤depth+2 by omega)]
      refine ⟨?_,aOut _⟩
      intro b seen
      rcases List.mem_cons.mp seen with rfl | rest
      · change Subtype (.arrow (canonical depth .demand identity) (canonical depth .producer identity))
          (.arrow (canonical depth .demand input) (canonical depth .producer out))
        rw [aIn,aOut,aId,aId]
        exact Order.subtype_refl _
      · rcases List.mem_cons.mp rest with rfl | no
        · change Accepts CastTable.empty ((tree (α := Fin N) depth).subst (canonical depth))
            (canonical depth .demand input)
          rw [tree_subst,aIn]
          exact fun k q h => (tree_probes CastTable.empty k depth q).mpr h
        · contradiction
    · simp [seed,MixedMono.emit,room,inside,MixedMono.pushInput] at built
  · simp [seed,MixedMono.emit,room] at built

private theorem canonical_path {N : Nat} (bank count depth start : Nat)
    (range : start+count=depth) (packet : Packet N)
    (built : MixedMono.emit root bank [] start (read count (seed depth)) = some packet) :
    BoundModel (canonical depth) packet.bounds ∧ packet.body.subst (canonical depth) = (tree start : MonoTy) := by
  induction count generalizing start packet with
  | zero =>
    have atDepth : start=depth := by omega
    subst start
    exact canonical_seed bank depth packet built
  | succ count ih =>
    by_cases room : start<N
    · cases before : MixedMono.emit (n := N) root bank [] (start+1) (read count (seed depth)) with
      | none => simp [read,MixedMono.emit,room,before] at built
      | some source =>
        simp [read,MixedMono.emit,room,before] at built
        subst packet
        obtain ⟨bounds,result⟩ := ih (start+1) (by omega) source before
        let key : Fin N := ⟨start,room⟩
        have observes : canonical depth .producer key = tree start := by
          simp [canonical,key,Nat.min_eq_left (show start≤depth by omega)]
        refine ⟨?_,observes⟩
        intro b member
        rcases List.mem_cons.mp member with rfl | rest
        · change Subtype (source.body.subst (canonical depth)) (.record (.cons 0 (canonical depth .producer key) .nil))
          rw [result,observes]
          exact Order.subtype_refl _
        · exact bounds b rest
    · simp [read,MixedMono.emit,room] at built

/-- The exact maximum per-slot node budget for a model of this real
emitted scheme is 3*n+1, for both polarities together. The fixed theorem
does not supply a cap for an arbitrary source program. -/
theorem exact_budget {N : Nat} (bank n cap : Nat) (packet : Packet N)
    (emitted : MixedMono.emit root bank [] 0 (program n) = some packet) :
    (∃ a : Assignment N, Intro.Compatible a ∧ BoundModel a packet.bounds ∧
      ∀ p i, nodeCount (a p i) ≤ cap) ↔ 3*n+1 ≤ cap := by
  constructor
  · rintro ⟨a,ok,edges,sizes⟩
    obtain ⟨key,large⟩ := source_packet_needs_size bank n packet emitted a ok edges
    exact Nat.le_trans large (sizes .producer key)
  · intro enough
    have checked := (canonical_path bank n n 0 (by omega) packet emitted).1
    exact ⟨canonical n,canonical_coherent n N,checked,
      fun p i => Nat.le_trans (canonical_size n N p i) enough⟩

#print axioms path_size
#print axioms projection_readback
#print axioms source_packet_needs_size
#print axioms program_typed
#print axioms program_packet_has_model
#print axioms exact_budget
end Yulang.Goal.SourceModelDepth
