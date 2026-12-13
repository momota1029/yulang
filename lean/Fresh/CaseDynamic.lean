import Fresh.CaseBundle

/-! The type parameters and the argument types of one monomorphic
    instance are known. The constructor tag and all values are dynamic.
    No source tables or constraint solving are needed after linking. -/
namespace Fresh.Effect.Branch.CaseTable.Dynamic
open Interval Fold.Local Bundle
open Regular.Nested.Args.Source.Link (Scalar)

structure Profile where
  params : Array Scalar
  args : Array Scalar
  target : Named.Term

def Profile.Valid (b : Profile) (f : Definition) :=
  b.params.size = f.decl.arity ∧ b.args.size = f.extra

def atType (xs : Array Scalar) (i : Nat) := xs[i]?.getD .int

def Profile.site (b : Profile) : Site :=
  ⟨fun i => (atType b.params i).term,fun i => (atType b.args i).term,b.target⟩

def Profile.kind (b : Profile) : Port → Scalar
  | .param i => atType b.params i
  | .arg i => atType b.args i
  | .atom a => a

def required (t : Plan) (b : Profile) : Center.System :=
  (kinds.filter fun a => t.ports.any fun p => decide (b.kind p = a)).map
    fun a => .le a.term b.target

theorem required_size (t b) : (required t b).length ≤ 2 := by
  rw [required,List.length_map]
  exact List.length_filter_le ..

theorem required_exact (t : Plan) (b d ρ) :
    Center.Satisfies d (required t b) ρ ↔ Center.Satisfies d (edges t b.site) ρ := by
  have eq (u) : b.site.term u = (b.kind u).term := by cases u <;> rfl
  simp only [Center.Satisfies,required,edges,List.forall_mem_map,List.mem_filter,
    List.any_eq_true,decide_eq_true_eq,Center.Meaning,eq]
  constructor
  · intro h u m
    exact h (b.kind u) ⟨by cases b.kind u <;> simp [kinds],u,m,rfl⟩
  · exact fun h _ ⟨_,u,m,e⟩ => e ▸ h u m

/-- Entry metadata is computed once. A nullary tag has no payload,
    even if another constructor uses the same type parameter. -/
def payloadType (b : Profile) (field : Option Nat) :=
  field.map (atType b.params)

def Matches (f : Definition) (b : Profile) (c : Call) :=
  c.args.map ScalarValue.kind = b.args ∧
  ∃ p, f.decl.field c.key = some p ∧ c.value.map ScalarValue.kind = payloadType b p

theorem shape {f : Definition} {b : Profile} {c : Call} (valid : b.Valid f)
    (h : Matches f b c) (target : c.target = b.target) :
    ∃ p, c.Shape f p ∧ ∀ d ρ, c.Fits p b.site d ρ := by
  obtain ⟨args,p,field,x⟩ := h
  have sz : c.args.size = f.extra := by rw [← valid.2,← args,Array.size_map]
  have some : p.isSome = c.value.isSome := by
    simpa [payloadType] using congrArg Option.isSome x.symm
  refine ⟨p,⟨field,some,sz⟩,fun d ρ => ⟨target.symm,?_,?_⟩⟩
  · intro i v hp hv
    simp only [payloadType,hp,hv,Option.map_some,Option.some.injEq] at x
    rw [x]
    exact Center.refl _ _
  · intro i v hit
    simp only [Profile.site,atType,← args,Array.getElem?_map,hit,Option.map_some,Option.getD_some]
    exact Center.refl _ _

def emitAction (b : Profile) (p : Option Nat) : Action → Item
  | .payload =>
    let a := (payloadType b p).getD .int
    .ok (.payload,⟨.input,⟨a,a⟩⟩)
  | .arg i =>
    let a := atType b.args i
    .ok (.arg i,⟨.input,⟨a,a⟩⟩)
  | .lit x => .ok (.zero,⟨.lit x.word,⟨.int,x.kind⟩⟩)
  | .abort msg => .error msg

theorem emit_correct {f : Definition} {b : Profile} {c : Call} {p}
    (m : Matches f b c) (frame : c.Shape f p) (a) (bound : Bound p f.extra a) :
    ∃ v, CaseTable.eval c a = some v ∧ Executes c (emitAction b p a) v := by
  obtain ⟨args,q,hq,x⟩ := m
  rw [frame.1] at hq
  cases hq
  cases a with
  | abort msg =>
    obtain ⟨text,h⟩ := (readable frame msg).mpr bound
    exact ⟨.error text,by rw [CaseTable.eval,h]; rfl,(msg.render_eq c.frame).trans h⟩
  | lit x => exact ⟨_,rfl,.int 0,rfl,rfl,(Fold.Local.encode x).symm⟩
  | payload =>
    obtain ⟨i,rfl⟩ := bound
    obtain ⟨v,hv⟩ := Option.isSome_iff_exists.mp frame.2.1.symm
    simp only [CaseTable.eval,emitAction,← x,hv,Option.map_some,Option.getD_some]
    exact ⟨_,rfl,v,hv,rfl,rfl⟩
  | arg i =>
    have lt : i < c.args.size := frame.2.2.symm ▸ (show i < f.extra from bound)
    have hi := Array.getElem?_eq_getElem lt
    simp only [CaseTable.eval,emitAction,atType,← args,Array.getElem?_map,hi,
      Option.map_some,Option.getD_some]
    exact ⟨_,rfl,_,hi,rfl,rfl⟩

theorem filled (f : Definition) (ok : f.Valid) : full (plan f).table = true := by
  simp only [plan,makePlan,List.size_toArray]
  refine (full_exact _ _ ?_).mpr ok.2.1
  intro r m
  obtain ⟨_,h,_⟩ := ok.2.2 r m
  exact ((f.decl.field_exact ..).mp h).1.symm

theorem present {t : Table} (ok : full t = true) :
    ∀ x ∈ t.toList, x.isSome = true := by
  intro x h
  obtain ⟨i,hit⟩ := List.mem_iff_getElem?.mp h
  rw [Array.getElem?_toList] at hit
  obtain ⟨lt,_⟩ := Array.getElem?_eq_some_iff.mp hit
  simp only [full,List.all_eq_true,List.mem_range] at ok
  simpa only [hit,Option.join_some] using ok i lt

theorem rows_exact (xs : List (Option Row)) (ok : ∀ x ∈ xs, x.isSome = true) :
    (xs.filterMap id).length = xs.length ∧
      ∀ i : Nat, (xs.filterMap id)[i]? = xs[i]?.join := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    obtain ⟨a,rfl⟩ := Option.isSome_iff_exists.mp (ok x (.head _))
    obtain ⟨len,eq⟩ := ih fun y m => ok y (.tail _ m)
    simp only [List.filterMap_cons,id_eq,List.length_cons,len,true_and]
    intro i
    cases i with
    | zero => rfl
    | succ => exact eq _

def lower (decl : Nominal.Decl) (b : Profile) (t : Plan) : List Item :=
  let layout := decl.layout.toArray
  (t.table.toList.filterMap id).map fun r =>
    emitAction b (layout[r.key.tag]?.join) r.body

def items (f : Definition) (b : Profile) :=
  lower f.decl b (plan f)

theorem items_at {f : Definition} (b : Profile) (ok : f.Valid) {k p}
    (field : f.decl.field k = some p) :
    ∃ r ∈ f.rows, Nominal.select f.rows k = some r ∧ r.key = k ∧
      (items f b)[k.tag]? = some (emitAction b p r.body) := by
  obtain ⟨r,m,sel,key⟩ := ok.2.1.lookup field
  obtain ⟨owner,hit⟩ := (f.decl.field_exact ..).mp field
  obtain ⟨lt,_⟩ := List.getElem?_eq_some_iff.mp hit
  have eq : (plan f).table[k.tag]? = some (some r) := by
    simp only [plan,makePlan,List.size_toArray,← sel]
    apply lookup _ _ _ lt
    intro a ha
    obtain ⟨_,h,_⟩ := ok.2.2 a ha
    exact ((f.decl.field_exact ..).mp h).1.symm.trans owner
  refine ⟨r,m,sel,key,?_⟩
  simp only [items,lower,List.getElem?_map,(rows_exact _ (present (filled f ok))).2,
    Array.getElem?_toList,eq,Option.join_some,Option.map_some,key,List.getElem?_toArray,hit]

structure Interface where
  owner : Nat
  tags : Array (Option Scalar)
  args : Array Scalar

def interface (f : Definition) (b : Profile) : Interface :=
  ⟨f.decl.owner,f.decl.layout.toArray.map (payloadType b),b.args⟩

/-- Walk corresponding argument positions only, stopping at the first
    mismatch. Count scalar comparisons independently of the tag count. -/
def compareArgs : List ScalarValue → List Scalar → Nat × Bool
  | [], [] => (0,true)
  | v :: vs, a :: as =>
    if v.kind = a then
      let rest := compareArgs vs as
      (rest.1 + 1, rest.2)
    else (1,false)
  | _, _ => (0,false)

theorem compare_exact (vs as) :
    (compareArgs vs as).2 = true ↔ vs.map ScalarValue.kind = as := by
  induction vs generalizing as with
  | nil => cases as <;> simp [compareArgs]
  | cons v vs ih =>
    cases as with
    | nil => simp [compareArgs]
    | cons a as => by_cases h : v.kind = a <;> simp [compareArgs,h,ih]

theorem comparisons (vs as) :
    (compareArgs vs as).1 ≤ min vs.length as.length := by
  induction vs generalizing as with
  | nil => cases as <;> simp [compareArgs]
  | cons v vs ih =>
    cases as with
    | nil => simp [compareArgs]
    | cons a as =>
      have := ih as
      rw [compareArgs]
      split <;> simp only [List.length_cons] <;> omega

def Interface.accept (a : Interface) (c : Call) : Bool :=
  decide (a.owner = c.key.owner ∧ a.tags[c.key.tag]? = some (c.value.map ScalarValue.kind)) &&
    (compareArgs c.args.toList a.args.toList).2

theorem accept_exact (f : Definition) (b : Profile) (c : Call) : (interface f b).accept c = true ↔ Matches f b c := by
  have eq : c.args.toList.map ScalarValue.kind = b.args.toList ↔ c.args.map ScalarValue.kind = b.args := by
    simp [← Array.toList_map]
  simp only [Interface.accept,interface,Bool.and_eq_true,compare_exact,eq,
    decide_eq_true_eq,Array.getElem?_map,List.getElem?_toArray,
    Option.map_eq_some_iff,Matches,Nominal.Decl.field_exact]
  exact ⟨fun ⟨⟨o,p,h,e⟩,args⟩ => ⟨args,p,⟨o,h⟩,e.symm⟩,
    fun ⟨args,p,⟨o,h⟩,e⟩ => ⟨⟨o,p,h,e.symm⟩,args⟩⟩

structure Program where
  abi : Interface
  body : Bundle.Image

structure Executable where
  abi : Interface
  body : Bundle.Loaded

def Program.link (p : Program) : Executable := ⟨p.abi,p.body.load⟩

def Executable.run (p : Executable) (native : Bool) (c : Call) :=
  if p.abi.accept c then p.body.run native c else none

def generate (f : Definition) (b : Profile) (base : Center.System) (d : Center.Declarations) :=
  if b.params.size = f.decl.arity ∧ b.args.size = f.extra then
    (compile f).bind fun t =>
      (Center.solve d (required t b ++ base)).map fun _ =>
        Program.mk (interface f b) (build (lower f.decl b t))
  else none

def Admissible (f : Definition) (b : Profile) (base d ρ) :=
  b.Valid f ∧ f.Valid ∧ Typing f b.site d ρ ∧ Center.Satisfies d base ρ

theorem generate_eq (f : Definition) (b : Profile) (base d out) :
    generate f b base d = some out ↔
    (∃ ρ, Admissible f b base d ρ) ∧
    out = ⟨interface f b,build (items f b)⟩ := by
  have sat (ρ) : Center.Satisfies d (required (plan f) b ++ base) ρ ↔
      Typing f b.site d ρ ∧ Center.Satisfies d base ρ := by
    rw [← constraints,← required_exact]
    simp only [Center.Satisfies,List.forall_mem_append]
  constructor
  · unfold generate
    split
    · rename_i abi
      intro eq
      obtain ⟨t,h,rest⟩ := Option.bind_eq_some_iff.mp eq
      obtain ⟨v,rfl⟩ := (compile_exact ..).mp h
      obtain ⟨ρ,sol,rfl⟩ := Option.map_eq_some_iff.mp rest
      exact ⟨⟨ρ,abi,v,(sat ρ).mp (Center.solve_sound sol)⟩,rfl⟩
    · intro h; contradiction
  · rintro ⟨⟨ρ,abi,v,ty⟩,rfl⟩
    obtain ⟨u,h⟩ := (Center.solve_exact ..).mpr ⟨ρ,(sat ρ).mpr ty⟩
    unfold Profile.Valid at abi
    rw [generate,ite_eq_left abi,Option.bind_eq_some_iff]
    exact ⟨_,(compile_exact ..).mpr ⟨v,rfl⟩,Option.map_eq_some_iff.mpr ⟨u,h,rfl⟩⟩

theorem complete (f b base d) :
    (∃ out, generate f b base d = some out) ↔ ∃ ρ, Admissible f b base d ρ := by
  simp only [generate_eq]
  exact ⟨fun ⟨_,h,_⟩ => h,fun ⟨ρ,h⟩ => ⟨_,⟨ρ,h⟩,rfl⟩⟩

theorem bounds {f b base d out} (ok : generate f b base d = some out) :
    out.body.code.Linked ∧ out.body.tags.size = f.decl.layout.length ∧
      out.body.code.code.length ≤ out.body.tags.size ∧
      out.body.code.entries.length ≤ out.body.tags.size := by
  obtain ⟨⟨_,_,v,_⟩,rfl⟩ := (generate_eq ..).mp ok
  obtain ⟨link,sz,code,entries⟩ := Bundle.bound (items f b)
  have len : (items f b).length = f.decl.layout.length := by
    rw [items,lower,List.length_map,(rows_exact _ (present (filled f v))).1]
    simp [plan,makePlan,size]
  exact ⟨link,sz.trans len,by rw [sz,code]; exact List.length_filterMap_le ..,sz.symm ▸ entries⟩

def Safe (d : Center.Declarations) (ρ : Named.Env) (target : Named.Term) : CaseTable.Result → Prop
  | .ok x => Below d ρ x.kind.term target
  | .error _ => True

theorem run {f b base d out} (gen : generate f b base d = some out) {c : Call}
    (m : Matches f b c) (native) :
    ∃ v, source f c = some v ∧ out.link.run native c = some (observe v) ∧
      ∀ ρ, Admissible f b base d ρ → Safe d ρ b.target v := by
  obtain ⟨⟨_,abi,valid,_⟩,rfl⟩ := (generate_eq ..).mp gen
  let actual : Call := { c with target := b.target }
  obtain ⟨p,frame,fit⟩ := shape (c := actual) abi m rfl
  obtain ⟨r,mem,sel,key,hit⟩ := items_at b valid frame.1
  obtain ⟨q,hq,bound⟩ := valid.2.2 r mem
  rw [key,frame.1] at hq
  cases hq
  obtain ⟨v,ev,body⟩ := emit_correct (c := actual) m frame r.body bound
  refine ⟨v,?_,?_,?_⟩
  · rw [source,sel,Option.bind_some]
    exact (show CaseTable.eval c r.body = CaseTable.eval actual r.body by cases r.body <;> rfl).trans ev
  · simp only [Program.link,Executable.run,(accept_exact ..).mpr m,↓reduceIte]
    have same : (build (items f b)).load.run native c =
        (build (items f b)).load.run native actual := by
      unfold Loaded.run
      dsimp only [actual]
      split <;> rfl
    rw [same]
    exact run_at (c := actual) hit body native
  · rintro ρ ⟨_,_,ty,_⟩
    obtain ⟨v',o,h,_,post⟩ := action frame (fit d ρ) r.body bound (ty r mem _ (key ▸ frame.1))
    rw [ev] at h
    cases h
    cases v with
    | error => trivial
    | ok x => cases o with
      | error => contradiction
      | ok => exact post.1

theorem rejected {f b base d out} (gen : generate f b base d = some out) (c native) :
    out.link.run native c = none ↔ ¬ Matches f b c := by
  constructor
  · intro h m
    obtain ⟨_,_,eq,_⟩ := run gen m native
    rw [eq] at h
    contradiction
  · intro h
    obtain ⟨_,rfl⟩ := (generate_eq ..).mp gen
    simp only [Program.link,Executable.run]
    exact ite_eq_right (mt (accept_exact ..).mp h)

end Fresh.Effect.Branch.CaseTable.Dynamic
