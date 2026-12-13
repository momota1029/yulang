import Fresh.CaseTable

/-! Specialization at a closed, known constructor. Each absent parameter
    occurs only to the left of a comparison to the same target. Taking
    that target as its witness eliminates the fresh hole entirely. -/
namespace Fresh.Effect.Branch.CaseTable
open Nominal Interval Fold.Local

structure Call where
  key : Nominal.Key
  value : Option ScalarValue
  args : Array ScalarValue
  target : Named.Term

def Call.Shape (c : Call) (f : Definition) (p : Option Nat) :=
  f.decl.field c.key = some p ∧ p.isSome = c.value.isSome ∧ c.args.size = f.extra

def display : ScalarValue → String
  | .int i => toString i
  | .bit b => toString b

def Call.frame (c : Call) : Message.Frame :=
  ⟨c.value.map display,fun i => c.args[i]?.map display⟩

theorem readable {f : Definition} {c : Call} {p} (shape : c.Shape f p) (m : Message) :
    (∃ text, Message.expand c.frame m.parts = some text) ↔ m.Bound p.isSome f.extra := by
  have args (i) : (c.frame.arg i).isSome = decide (i < f.extra) := by
    rw [← shape.2.2]
    by_cases h : i < c.args.size <;> simp [Call.frame,h]
  rw [← Option.isSome_iff_exists,Message.available _ _ args,shape.2.1]
  simp [Call.frame]

def Call.Fits (c : Call) (p : Option Nat) (s : Site) (d ρ) :=
  s.target = c.target ∧
  (∀ i x, p = some i → c.value = some x → Below d ρ x.kind.term (s.params i)) ∧
  ∀ i x, c.args[i]? = some x → Below d ρ x.kind.term (s.args i)

def site (c : Call) (p : Option Nat) : Site :=
  ⟨fun i => if p = some i then (c.value.map (·.kind.term)).getD c.target else c.target,
   fun i => (c.args[i]?.map (·.kind.term)).getD c.target,c.target⟩

theorem fits (c : Call) (p d ρ) : c.Fits p (site c p) d ρ := by
  refine ⟨rfl,?_,?_⟩
  · intro i x hp hx
    simp only [site,hp,hx,↓reduceIte,Option.map_some,Option.getD_some]
    exact Center.refl _ _
  · intro i x hx
    simp only [site,hx,Option.map_some,Option.getD_some]
    exact Center.refl _ _

theorem eliminate (f : Definition) (c : Call) (p d ρ) :
    Typing f (site c p) d ρ ↔ ∃ s, c.Fits p s d ρ ∧ Typing f s d ρ := by
  refine ⟨fun h => ⟨_,fits ..,h⟩,?_⟩
  rintro ⟨s,⟨e,arg,more⟩,ty⟩ r m a ha
  have h := ty r m a ha
  cases hb : r.body <;> rw [hb] at h
  case payload =>
    intro i hi
    by_cases hp : p = some i
    · cases hx : c.value with
      | some x =>
        simp only [site,hp,hx,↓reduceIte,Option.map_some,Option.getD_some]
        exact Center.trans (arg i x hp hx) (e ▸ h i hi)
      | none =>
        simp only [site,hp,hx,↓reduceIte,Option.map_none,Option.getD_none]
        exact Center.refl _ _
    · simp only [site,hp,↓reduceIte]
      exact Center.refl _ _
  case arg i =>
    cases hx : c.args[i]? with
    | some x =>
      simp only [Returns,site,hx,Option.map_some,Option.getD_some]
      exact Center.trans (more i x hx) (e ▸ h)
    | none =>
      simp only [Returns,site,hx,Option.map_none,Option.getD_none]
      exact Center.refl _ _
  case lit x => simp only [Returns,site]; exact e ▸ h
  case abort => trivial

structure Entry where
  input : ScalarValue
  out : Regular.Nested.Args.Source.Link.Scalar
  code : Mono.Code

def Entry.signature (e : Entry) : Regular.Nested.Args.Source.Link.Signature :=
  ⟨e.input.kind,e.out⟩

def Entry.image (e : Entry) : Mono.Image :=
  ⟨[(0,e.code)],[Mono.specialize 0 e.signature]⟩

def Entry.run (e : Entry) (m : Mono.Machine) :=
  (Mono.specialize 0 e.signature).run (fun _ => e.code.run m) e.input.toValue

def emit (literal : Bool) (x : ScalarValue) : Entry :=
  if literal then ⟨.int 0,x.kind,(Fold.Atom.lit x.word).code⟩
  else ⟨x,x.kind,Fold.Atom.input.code⟩

theorem emitted (b x) : (emit b x).image.Linked ∧
    ∀ m, (emit b x).run m = .ok x.toValue := by
  constructor
  · cases b <;> simp [emit,Mono.Image.Linked,Entry.image,Mono.specialized,Fold.Atom.code,
      Mono.Code.targets,Mono.Instr.targets]
  · intro m
    rw [Entry.run,Mono.entry_eq _ _ _ _ (Fold.Local.accepts (emit b x).input)]
    cases b
    · exact Mono.decoded (Fold.Local.accepts x)
    · change Mono.decode x.kind (Int.ofNat x.word) = _
      rw [← Fold.Local.encode]
      exact Mono.decoded (Fold.Local.accepts x)

abbrev Result := Except String ScalarValue
abbrev Output := Except String Entry

def eval (c : Call) : Action → Option Result
  | .payload => c.value.map Except.ok
  | .arg i => c.args[i]?.map Except.ok
  | .lit x => some (.ok x)
  | .abort msg => (Message.expand c.frame msg.parts).map Except.error

def lower (c : Call) : Action → Option Output
  | .payload => c.value.map fun x => .ok (emit false x)
  | .arg i => c.args[i]?.map fun x => .ok (emit false x)
  | .lit x => some (.ok (emit true x))
  | .abort msg => (msg.render c.frame).map Except.error

def source (f : Definition) (c : Call) :=
  (select f.rows c.key).bind fun r => eval c r.body

def dispatch (t : Plan) (c : Call) :=
  (t.table[c.key.tag]?.join).bind fun r => lower c r.body

def Correct (d : Center.Declarations) (ρ : Named.Env) (target : Named.Term) :
    Result → Output → Prop
  | .error a, .error b => a = b
  | .ok x, .ok e => Below d ρ x.kind.term target ∧ e.image.Linked ∧
      ∀ m, e.run m = .ok x.toValue
  | _, _ => False

theorem action {f : Definition} {c : Call} {p s d ρ} (shape : c.Shape f p)
    (fit : c.Fits p s d ρ) (a) (bound : Bound p f.extra a) (ty : Returns s d ρ p a) :
    ∃ v o, eval c a = some v ∧ lower c a = some o ∧ Correct d ρ c.target v o := by
  have ok := readable shape
  obtain ⟨_,arity,sz⟩ := shape
  obtain ⟨e,arg,more⟩ := fit
  cases a with
  | abort msg =>
    obtain ⟨text,h⟩ := (ok msg).mpr bound
    simp only [eval,lower,Message.render_eq,h,Option.map_some]
    exact ⟨_,_,rfl,rfl,rfl⟩
  | lit x => exact ⟨_,_,rfl,rfl,e ▸ ty,emitted true x⟩
  | payload =>
    obtain ⟨i,rfl⟩ := bound
    obtain ⟨x,hx⟩ := Option.isSome_iff_exists.mp arity.symm
    rw [eval,lower,hx]
    exact ⟨_,_,rfl,rfl,Center.trans (arg i x rfl hx) (e ▸ ty i rfl),emitted false x⟩
  | arg i =>
    have lt : i < c.args.size := sz.symm ▸ (show i < f.extra from bound)
    have hx := Array.getElem?_eq_getElem lt
    rw [eval,lower,hx]
    exact ⟨_,_,rfl,rfl,Center.trans (more _ _ hx) (e ▸ ty),emitted false _⟩

theorem dispatch_correct {f : Definition} {t} (ok : compile f = some t)
    {c : Call} {p s d ρ} (shape : c.Shape f p) (fit : c.Fits p s d ρ)
    (ty : Typing f s d ρ) :
    ∃ v o, source f c = some v ∧ dispatch t c = some o ∧ Correct d ρ c.target v o := by
  obtain ⟨⟨_,cov,valid⟩,rfl⟩ := (compile_exact ..).mp ok
  obtain ⟨r,m,sel,key⟩ := cov.lookup shape.1
  obtain ⟨a,h,b⟩ := valid r m
  rw [key,shape.1] at h
  cases h
  obtain ⟨owner,hit⟩ := (f.decl.field_exact ..).mp shape.1
  obtain ⟨lt,_⟩ := List.getElem?_eq_some_iff.mp hit
  have eq := lookup _ f.rows c.key lt fun r m => by
    obtain ⟨_,e,_⟩ := valid r m
    exact ((f.decl.field_exact ..).mp e).1.symm.trans owner
  simp only [dispatch,source,plan,makePlan,List.size_toArray,eq,sel,Option.join_some,
    Option.bind_some]
  exact action shape fit r.body b (ty r m _ (key ▸ shape.1))

open Regular.Nested.Args.Source.Link (Scalar)

def scalar (c : Call) (p : Option Nat) : Port → Option Scalar
  | .param i => if p = some i then c.value.map (·.kind) else none
  | .arg i => c.args[i]?.map (·.kind)
  | .atom a => some a

theorem realize (c p u) :
    (site c p).term u = ((scalar c p u).map Scalar.term).getD c.target := by
  cases u with
  | atom => rfl
  | param i => by_cases h : p = some i <;> cases hx : c.value <;> simp [site,Site.term,scalar,h,hx]
  | arg i => cases hx : c.args[i]? <;> simp [site,Site.term,scalar,hx]

def kinds : List Scalar := [.int,.bool]

def compact (t : Plan) (c : Call) (p : Option Nat) : Center.System :=
  (kinds.filter fun a => t.ports.any fun u => decide (scalar c p u = some a)).map
    fun a => .le a.term c.target

theorem compact_size (t c p) : (compact t c p).length ≤ 2 := by
  rw [compact,List.length_map]
  exact List.length_filter_le ..

theorem compact_exact (t c p d ρ) :
    Center.Satisfies d (compact t c p) ρ ↔ Center.Satisfies d (edges t (site c p)) ρ := by
  simp only [Center.Satisfies,compact,edges,List.forall_mem_map,List.mem_filter,
    List.any_eq_true,decide_eq_true_eq,Center.Meaning,realize]
  constructor
  · intro h u hu
    cases hx : scalar c p u with
    | none => exact Center.refl _ _
    | some a => exact h a ⟨by cases a <;> simp [kinds],u,hu,hx⟩
  · rintro h a ⟨_,u,m,hx⟩
    have le := h u m
    rw [hx] at le
    exact le

def checkCall (f : Definition) (c : Call) (p base d) :=
  (compile f).bind fun t => (Center.solve d (compact t c p ++ base)).map fun _ => t

theorem checkCall_exact (f c p base d) :
    (∃ t, checkCall f c p base d = some t) ↔ ∃ ρ, Accepts f [site c p] base d ρ := by
  have eq (t : Plan) : (∃ ρ, Center.solve d (compact t c p ++ base) = some ρ) ↔
      ∃ ρ, Center.solve d (system t [site c p] base) = some ρ := by
    rw [Center.solve_exact,Center.solve_exact]
    apply exists_congr
    intro ρ
    simp only [system,List.flatMap_cons,List.flatMap_nil,List.append_nil,
      Center.Satisfies,List.forall_mem_append]
    exact and_congr_left' (compact_exact ..)
  rw [← complete]
  simp only [checkCall,solve,Option.bind_eq_some_iff,Option.map_eq_some_iff]
  constructor
  · rintro ⟨_,t,h,ρ,ok,rfl⟩
    obtain ⟨u,r⟩ := (eq t).mp ⟨ρ,ok⟩
    exact ⟨_,_,h,u,r,rfl⟩
  · rintro ⟨_,t,h,ρ,ok,rfl⟩
    obtain ⟨u,r⟩ := (eq t).mpr ⟨ρ,ok⟩
    exact ⟨_,_,h,u,r,rfl⟩

def generate (f : Definition) (c : Call) (base : Center.System) (d : Center.Declarations) : Option Output :=
  (f.decl.field c.key).bind fun p =>
    if p.isSome = c.value.isSome ∧ c.args.size = f.extra then
      (checkCall f c p base d).bind fun t => dispatch t c
    else none

def Admissible (f : Definition) (c : Call) (base d ρ) :=
  f.Valid ∧ Center.Satisfies d base ρ ∧
    ∃ p s, c.Shape f p ∧ c.Fits p s d ρ ∧ Typing f s d ρ

theorem generate_exact (f : Definition) (c : Call) (base d) :
    (∃ o, generate f c base d = some o) ↔ ∃ ρ, Admissible f c base d ρ := by
  constructor
  · rintro ⟨o,h⟩
    obtain ⟨p,hp,h⟩ := Option.bind_eq_some_iff.mp h
    split at h
    · rename_i shape
      obtain ⟨t,ok,_⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨ρ,v,b,rest⟩ := (checkCall_exact ..).mp ⟨t,ok⟩
      exact ⟨ρ,v,rest,p,_,⟨hp,shape⟩,fits ..,b _ (.head _)⟩
    · contradiction
  · rintro ⟨ρ,v,rest,p,s,shape,fit,ty⟩
    have b := (eliminate ..).mpr ⟨s,fit,ty⟩
    obtain ⟨t,ok⟩ := (checkCall_exact f c p base d).mpr
      ⟨ρ,v,by simpa using b,rest⟩
    obtain ⟨_,hc,he⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨_,_,rfl⟩ := Option.map_eq_some_iff.mp he
    obtain ⟨_,o,_,hit,_⟩ := dispatch_correct hc shape fit ty
    exact ⟨o,by simp only [generate,shape.1,Option.bind_some,ite_eq_left shape.2,ok,hit]⟩

theorem generate_sound {f : Definition} {c : Call} {base d o}
    (ok : generate f c base d = some o) :
    ∀ ρ, Admissible f c base d ρ → ∃ v, source f c = some v ∧ Correct d ρ c.target v o := by
  rintro ρ ⟨_,_,p,s,shape,fit,ty⟩
  simp only [generate,shape.1,Option.bind_some,ite_eq_left shape.2] at ok
  obtain ⟨_,sol,hit⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨_,hc,he⟩ := Option.bind_eq_some_iff.mp sol
  obtain ⟨_,_,rfl⟩ := Option.map_eq_some_iff.mp he
  obtain ⟨v,_,h,k,post⟩ := dispatch_correct hc shape fit ty
  rw [k] at hit
  cases hit
  exact ⟨v,h,post⟩

open Yulang.NominalListViews

/-- The two standard library arms, after resolving the constructor
    names and evaluating the message interpolation on the failing path. -/
def indexDef (msg : String) : Definition :=
  ⟨⟨0,1,[none,some 0]⟩,0,[⟨⟨0,1⟩,.payload⟩,⟨⟨0,0⟩,.abort msg⟩]⟩

def outcome {n : Nat} : Result → Fatal.Run n ScalarValue
  | .ok x => Fatal.value x
  | .error msg => Fatal.stop msg

theorem index_agrees {n : Nat} (msg) (xs : List ScalarValue) (i) (target) :
    let x := integerIndex xs i
    let c : Call := ⟨⟨0,if x.isSome then 1 else 0⟩,x,#[],target⟩
    (source (indexDef msg) c).map (outcome (n := n)) = some (Fatal.index msg xs i) := by
  unfold Fatal.index
  cases integerIndex xs i with
  | some => rfl
  | none =>
    change ((some (msg ++ "")).map Except.error : Option Result).map outcome = _
    rw [String.append_empty]
    rfl

theorem index_formatted {n : Nat} (xs : List ScalarValue) (i) (target) :
    let x := integerIndex xs i
    let c : Call := ⟨⟨0,if x.isSome then 1 else 0⟩,x,#[],target⟩
    (source (indexDef (Message.diagnostic i xs.length)) c).map (outcome (n := n)) =
      Message.index xs i := by
  rw [Message.index_eq]
  exact index_agrees ..

end Fresh.Effect.Branch.CaseTable
