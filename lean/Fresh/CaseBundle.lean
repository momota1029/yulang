import Fresh.CaseImage
import Fresh.NativeDrive

/-! One dense scalar program for every returning arm of a case.
    The tag table stores a source slot and a compact entry number or a
    terminal diagnostic. A terminal arm occupies no machine code slot. -/
namespace Fresh.Effect.Branch.CaseTable.Bundle
open Regular.Nested.Args.Source
open Fold.Local

inductive Slot where
  | payload
  | arg (i : Nat)
  | zero

structure Kernel where
  op : Fold.Atom
  sig : Link.Signature

def image (ks : List Kernel) : Mono.Image :=
  let numbered := ks.zipIdx
  ⟨numbered.map fun (k,i) => (i,k.op.code),
   numbered.map fun (k,i) => Mono.specialize i k.sig⟩

theorem distinct (ks : List Kernel) (i) :
    (List.map Prod.snd (ks.zipIdx i)).Nodup := by
  induction ks generalizing i with
  | nil => simp
  | cons k ks ih =>
    rw [List.zipIdx_cons,List.map_cons,List.nodup_cons]
    refine ⟨?_,ih _⟩
    intro h
    obtain ⟨⟨x,j⟩,m,e⟩ := List.mem_map.mp h
    have ge := (List.mem_zipIdx m).1
    change j = i at e
    omega

theorem linked (ks) : (image ks).Linked := by
  have labels : (image ks).code.map Prod.fst = ks.zipIdx.map Prod.snd := by
    simp [image,List.map_map,Function.comp_def]
  refine ⟨?_,?_,?_⟩
  · rw [labels]
    exact distinct ..
  · intro d hd
    obtain ⟨⟨k,i⟩,_,rfl⟩ := List.mem_map.mp hd
    change k.op.code.targets ⊆ _
    cases k.op <;> simp [Fold.Atom.code,Mono.Code.targets,Mono.Instr.targets]
  · intro a ha
    obtain ⟨⟨k,i⟩,mem,rfl⟩ := List.mem_map.mp ha
    rw [labels,Mono.specialized]
    exact List.mem_map.mpr ⟨_,mem,rfl⟩

def invoke (native : Bool) (code : Mono.Dense) (i : Nat) (v : Regular.Nested.Args.Source.Value) :=
  if native then Mono.Native.invoke code i 1 v else code.run i 1 v

def word (x : Int) : Fold.Atom → Int
  | .input => x
  | .lit n => Int.ofNat n

theorem invoke_eq {ks : List Kernel} {i k} (atK : ks[i]? = some k) (native x)
    (ok : k.sig.arg.Accepts x) :
    invoke native (image ks).load i x =
      (Link.Outcome.ok (word (Mono.encode x) k.op)).bind (Mono.decode k.sig.out) := by
  have hit : (image ks).entries[i]? = some (Mono.specialize i k.sig) := by
    simp only [image,List.getElem?_map,List.getElem?_zipIdx,atK,Option.map_some,Nat.zero_add]
  have mem : (i,k.op.code) ∈ (image ks).code := by
    apply List.mem_iff_getElem?.mpr
    exact ⟨i,by simp [image,atK]⟩
  have relocated : (Mono.specialize i k.sig).relocate (image ks).pc =
      Mono.specialize ((image ks).pc i) k.sig := by
    generalize k.sig = s
    obtain ⟨a,b⟩ := s
    cases a <;> cases b <;> rfl
  simp only [invoke,Mono.Native.invoke_exact,ite_self,Mono.Dense.run,Mono.load_entry,hit,
    Option.map_some,relocated,Mono.entry_eq _ _ _ _ ok]
  have fetch : (image ks).load.fetch ((image ks).pc i) =
      some (k.op.code.relocate (image ks).pc) := Mono.load_fetch (linked ks) mem
  rw [Mono.dispatch]
  simp only [fetch]
  cases k.op <;> rfl

abbrev Item := Except Message (Slot × Kernel)
abbrev Route := Except Message (Slot × Nat)

def pack : List Item → Nat → List Route × List Kernel
  | [], _ => ([],[])
  | .error msg :: more, start =>
    let (rs,ks) := pack more start
    (.error msg :: rs,ks)
  | .ok (s,k) :: more, start =>
    let (rs,ks) := pack more (start + 1)
    (.ok (s,start) :: rs,k :: ks)

theorem sizes (xs start) :
    (pack xs start).1.length = xs.length ∧
    (pack xs start).2.length = (xs.filterMap Except.toOption).length := by
  induction xs generalizing start with
  | nil => simp [pack]
  | cons x xs ih =>
    cases x with
    | error => simpa [pack,List.filterMap_cons,Except.toOption] using ih start
    | ok p => cases p; simpa [pack,List.filterMap_cons,Except.toOption] using ih (start+1)

def Found (rs : List Route) (ks : List Kernel) (start i : Nat) : Item → Prop
  | .error msg => rs[i]? = some (.error msg)
  | .ok (s,k) => ∃ j, rs[i]? = some (.ok (s,start+j)) ∧ ks[j]? = some k

theorem pack_at {xs : List Item} {i a} (hit : xs[i]? = some a) (start) :
    Found (pack xs start).1 (pack xs start).2 start i a := by
  induction xs generalizing start i with
  | nil => simp at hit
  | cons x xs ih =>
    cases i with
    | zero =>
      cases hit
      cases a with
      | error => rfl
      | ok p => cases p; exact ⟨0,rfl,rfl⟩
    | succ i =>
      cases x with
      | error msg =>
        cases a with
        | error => exact ih hit start
        | ok p => cases p; exact ih hit start
      | ok p =>
        cases p
        cases a with
        | error => exact ih hit (start+1)
        | ok q =>
          cases q
          obtain ⟨j,r,h⟩ := ih hit (start+1)
          exact ⟨j+1,by simpa [pack,show start+1+j = start+(j+1) by omega] using r,h⟩

structure Image where
  tags : Array Route
  code : Mono.Image

def build (xs : List Item) : Image :=
  let (rs,ks) := pack xs 0
  ⟨rs.toArray,image ks⟩

theorem bound (xs : List Item) :
    (build xs).code.Linked ∧ (build xs).tags.size = xs.length ∧
    (build xs).code.code.length = (xs.filterMap Except.toOption).length ∧
    (build xs).code.entries.length ≤ xs.length := by
  refine ⟨linked _,?_⟩
  simp only [build,image,List.length_map,List.length_zipIdx,List.size_toArray,
    (sizes xs 0).1,(sizes xs 0).2,true_and]
  exact List.length_filterMap_le ..

structure Loaded where
  tags : Array Route
  code : Mono.Dense

def Image.load (m : Image) : Loaded := ⟨m.tags,m.code.load⟩

def Slot.read (c : Call) : Slot → Option ScalarValue
  | .payload => c.value
  | .arg i => c.args[i]?
  | .zero => some (.int 0)

abbrev Observation := Except String (Link.Outcome Regular.Nested.Args.Source.Value)

def Loaded.run (m : Loaded) (native : Bool) (c : Call) : Option Observation :=
  match m.tags[c.key.tag]? with
  | none => none
  | some (.error msg) => (msg.render c.frame).map Except.error
  | some (.ok (s,i)) =>
    (s.read c).map fun x => .ok (invoke native m.code i x.toValue)

def observe : CaseTable.Result → Observation
  | .error msg => .error msg
  | .ok x => .ok (.ok x.toValue)

def Executes (c : Call) : Item → CaseTable.Result → Prop
  | .error msg, .error msg' => msg.render c.frame = some msg'
  | .ok (s,k), .ok y => ∃ x, s.read c = some x ∧ k.sig = ⟨x.kind,y.kind⟩ ∧
      word (Mono.encode x.toValue) k.op = Mono.encode y.toValue
  | _, _ => False

theorem run_at {xs : List Item} {c : Call} {a v} (hit : xs[c.key.tag]? = some a)
    (ok : Executes c a v) (native) :
    (build xs).load.run native c = some (observe v) := by
  have found := pack_at hit 0
  simp only [build,Image.load,Loaded.run,List.getElem?_toArray]
  cases a with
  | error msg =>
    cases v with
    | ok => contradiction
    | error other =>
      change msg.render c.frame = some other at ok
      change (pack xs 0).1[c.key.tag]? = some (.error msg) at found
      simp only [found,ok,Option.map_some]
      rfl
  | ok pair =>
    obtain ⟨s,k⟩ := pair
    cases v with
    | error => contradiction
    | ok y =>
      obtain ⟨j,hj,hk⟩ := found
      obtain ⟨x,hx,ty,val⟩ := ok
      have accepts : k.sig.arg.Accepts x.toValue := by
        rw [ty]
        exact Fold.Local.accepts x
      simp only [hj,Nat.zero_add,hx,Option.map_some,invoke_eq hk native _ accepts,
        val,ty,Link.Outcome.bind,observe,Mono.decoded (Fold.Local.accepts y)]

end Fresh.Effect.Branch.CaseTable.Bundle
