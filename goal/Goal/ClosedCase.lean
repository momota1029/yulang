import Goal.ComputedLet
import Goal.MonomorphicCtor

set_option warningAsError true
set_option autoImplicit false

namespace Yulang.Goal.ClosedCase

mutual
  def encode : AnnotationTy Empty → AnnotationTy (Fin 0)
    | .param i => nomatch i
    | .int => .int
    | .bool => .bool
    | .unit => .unit
    | .never => .never
    | .any => .any
    | .arrow d r => .arrow (encode d) (encode r)
    | .record fields => .record (encodeFields fields)
    | .nominal f => .nominal f
  termination_by structural t => t

  def encodeFields : List (Nat × AnnotationTy Empty) → List (Nat × AnnotationTy (Fin 0))
    | [] => []
    | (label,t)::tail => (label,encode t)::encodeFields tail
  termination_by structural fields => fields
end

mutual
  theorem encode_exact (a : AnnotationTy Empty) (pol : Polarity) :
      ComputedLet.closed (encode a) pol = a.toTy pol := by
    cases a with
    | param i => exact nomatch i
    | arrow x y =>
      change Ty.arrow (ComputedLet.closed (encode x) pol.flip)
        (ComputedLet.closed (encode y) pol) = .arrow (x.toTy pol.flip) (y.toTy pol)
      rw [encode_exact x pol.flip,encode_exact y pol]
    | record fs => exact encode_fields_exact fs pol
    | _ => rfl

  theorem encode_fields_exact (fs : List (Nat × AnnotationTy Empty)) (pol : Polarity) :
      ComputedLet.closed (.record (encodeFields fs)) pol = (AnnotationTy.record fs).toTy pol := by
    cases fs with
    | nil => rfl
    | cons field tail =>
      rcases field with ⟨label,v⟩
      have head := encode_exact v pol
      have tailEq := congrArg ComputedLet.rowPart (encode_fields_exact tail pol)
      change Ty.record (.cons label (ComputedLet.closed (encode v) pol)
        (ComputedLet.rowPart (ComputedLet.closed (.record (encodeFields tail) ) pol))) =
        Ty.record (.cons label (v.toTy pol) (ComputedLet.rowPart ((AnnotationTy.record tail).toTy pol)))
      rw [head,tailEq]
end

abbrev TypeCode := AnnotationTy (Fin 0)
abbrev TypeRow := List TypeCode

def types (codes : TypeRow) : List MonoTy := codes.map (fun code => ComputedLet.closed code .producer)

def extend (env : Env) (codes : TypeRow) : Env :=
  ⟨codes.map ComputedLet.signature ++ env.locals,env.enums⟩

def scope (env : Env) (codes : TypeRow) : List Binding :=
  (types codes).map Binding.mono ++ env.locals.map Binding.signature

private theorem readMap (env : Env) (codes : TypeRow) :
      LiteralLet.ContextMap env.enums ((extend env codes).locals.map Binding.signature) (scope env codes) := by
  induction codes with
  | nil => exact LiteralLet.sameContext _ _
  | cons hd tl ih =>
    apply LiteralLet.ContextMap.cons ?_ ih
    apply LiteralLet.BindingMap.direct
    intro p ty dst i atI old
    cases old with
    | signature bound =>
      rw [ComputedLet.signature_only hd bound]
      exact LocalTyping.var atI BindingTyping.mono

private theorem writeMap (env : Env) (codes : TypeRow) :
      LiteralLet.ContextMap env.enums (scope env codes) ((extend env codes).locals.map Binding.signature) := by
  induction codes with
  | nil => exact LiteralLet.sameContext _ _
  | cons hd tl ih =>
    apply LiteralLet.ContextMap.cons ?_ ih
    apply LiteralLet.BindingMap.direct
    intro p ty dst i atI old
    cases old
    exact LocalTyping.var atI (BindingTyping.signature (ComputedLet.signature_instance hd))

theorem scope_iff (env : Env) (codes : TypeRow) (body : Expr) (out : MonoTy) :
    LocalTyping env.enums (scope env codes) body out ↔ Typing (extend env codes) body out :=
  ⟨fun h => LiteralLet.transport (enums := env.enums) h (writeMap env codes),
    fun h => LiteralLet.transport (enums := env.enums) h (readMap env codes)⟩

/-- Only constructors declared for the actual family, and with exactly
the authored number of payload binders, enter the branch compiler. -/
def plan (env : Env) (family : Nat) : Pattern → Option TypeRow
  | .wildcard => some []
  | .bind => some [.nominal family]
  | .ctor declared tag arity =>
    if declared = family then do
      let d ← env.enums[family]?
      let fields ← d.constructors[tag]?
      if fields.length = arity then some (fields.map encode) else none
    else none

def Matches (enums : List EnumDecl) (type : MonoTy) : Pattern → List MonoTy → Prop
  | .wildcard, vals => vals=[]
  | .bind, vals => vals=[type]
  | .ctor family tag arity, vals =>
    type=.nominal family ∧
      ∃ declaration args, enums[family]? = some declaration ∧ declaration.constructors[tag]? = some args ∧
        vals = args.map (AnnotationTy.toTy .producer) ∧ args.length = arity

theorem plan_matches (env : Env) (family : Nat) (pat : Pattern) (codes : TypeRow)
    (found : plan env family pat = some codes) :
    Matches env.enums (.nominal family) pat (types codes) := by
  cases pat with
  | wildcard => simp [plan] at found; subst codes; rfl
  | bind => simp [plan] at found; subst codes; rfl
  | ctor declared tag arity =>
    by_cases same : declared=family
    · subst declared
      cases present : env.enums[family]? with
      | none => simp [plan,present] at found
      | some d =>
        cases read : d.constructors[tag]? with
        | none => simp [plan,present,read] at found
        | some args =>
          by_cases fits : args.length=arity
          · simp [plan,present,read,fits] at found
            subst codes
            refine ⟨rfl,d,args,present,read,?_ ,fits⟩
            simp only [types,List.map_map,Function.comp_def,encode_exact]
          · simp [plan,present,read,fits] at found
    · simp [plan,same] at found

theorem matches_unique (env : Env) (family : Nat) (pat : Pattern) (a b : List MonoTy)
    (first : Matches env.enums (.nominal family) pat a)
    (second : Matches env.enums (.nominal family) pat b) : a=b := by
  cases pat with
  | wildcard => exact first.trans second.symm
  | bind => exact first.trans second.symm
  | ctor f tag arity =>
    obtain ⟨_,d,args,head,parsed,results,_⟩ := first
    obtain ⟨_,d',args',head',parsed',results',_⟩ := second
    have same := Option.some.inj (head.symm.trans head')
    subst d'
    have eq := Option.some.inj (parsed.symm.trans parsed')
    subst args'
    exact results.trans results'.symm

def tagged (family : Nat) : Pattern → Bool
  | .ctor f _ _ => f == family
  | _ => false

def defaultArm : Pattern → Bool
  | .wildcard | .bind => true
  | _ => false

def hasTag (family tag : Nat) : Pattern → Bool
  | .ctor f t _ => family == f && tag == t
  | _ => false

def header (env : Env) (family : Nat) (arms : List (Pattern × Expr)) : Bool :=
  (arms.any (fun arm => tagged family arm.1)) &&
    (arms.any (fun arm => defaultArm arm.1) ||
      match env.enums[family]? with
      | none => false
      | some e => (List.range e.constructors.length).all
        (fun tag => arms.any (fun arm => hasTag family tag arm.1)))

def CoveredHeader (enums : List EnumDecl) (t : MonoTy) (arms : List (Pattern × Expr)) : Prop :=
  (∃ arm ∈ arms, defaultArm arm.1 = true) ∨
    ∃ family decl, t = .nominal family ∧ enums[family]? = some decl ∧
      ∀ tag, tag < decl.constructors.length → ∃ arm ∈ arms, hasTag family tag arm.1 = true

theorem header_details (env : Env) (family : Nat) (arms : List (Pattern × Expr))
    (ok : header env family arms = true) :
    arms ≠ [] ∧ CoveredHeader env.enums (.nominal family) arms := by
  obtain ⟨has,covers⟩ := Bool.and_eq_true_iff.mp ok
  refine ⟨?_ ,?_⟩
  · intro eq
    subst arms
    contradiction
  · rcases Bool.or_eq_true_iff.mp covers with onDefault | onTags
    · exact Or.inl (List.any_eq_true.mp onDefault)
    · cases live : env.enums[family]? with
      | none => rw [live] at onTags; contradiction
      | some decl =>
        rw [live] at onTags
        refine Or.inr ⟨family,decl,rfl,live,?_⟩
        intro tag lt
        exact List.any_eq_true.mp (List.all_eq_true.mp onTags tag (List.mem_range.mpr lt))

theorem consArm {env : Env} {input out : MonoTy} {pat : Pattern} {e : Expr} {codes : TypeRow}
    {arms : List (Pattern × Expr)} (fits : Matches env.enums input pat (types codes))
    (head : Typing (extend env codes) e out)
    (tail : ArmsTyping env.enums (env.locals.map Binding.signature) input arms out) :
    ArmsTyping env.enums (env.locals.map Binding.signature) input ((pat,e)::arms) out := by
  exact ArmsTyping.cons (locals := types codes) fits ((scope_iff _ _ _ _).mpr head) tail

theorem localTypingWithCover (env : Env) (ctx : List Binding) (src : Expr) (input out : MonoTy)
    (arms : List (Pattern × Expr)) (nonempty : arms ≠ [])
    (cover : CoveredHeader env.enums input arms)
    (initial : LocalTyping env.enums ctx src input)
    (typed : ArmsTyping env.enums ctx input arms out) :
    LocalTyping env.enums ctx (.caseE src arms) out := by
  refine LocalTyping.caseE initial nonempty ?_ typed
  rcases cover with ⟨⟨pat,body⟩,inside,seen⟩ | ⟨nominal,decl,source,seen,found⟩
  · refine Or.inl ⟨(pat,body),inside,?_⟩
    cases pat <;> exact seen
  · refine Or.inr ⟨nominal,decl,source,seen,?_⟩
    intro t lt
    obtain ⟨⟨pat,body⟩,inside,valid⟩ := found t lt
    refine ⟨(pat,body),inside,?_⟩
    cases pat <;> exact valid

theorem localTypingOfArms (env : Env) (ctx : List Binding) (src : Expr) (family : Nat) (arms : List (Pattern × Expr))
    (out : MonoTy) (okay : header env family arms = true)
    (initial : LocalTyping env.enums ctx src (Ty.nominal family : MonoTy))
    (typed : ArmsTyping env.enums ctx (.nominal family) arms out) :
    LocalTyping env.enums ctx (.caseE src arms) out := by
  obtain ⟨nonempty,cover⟩ := header_details env family arms okay
  exact localTypingWithCover env ctx src (.nominal family) out arms nonempty cover initial typed


theorem typingOfArms (env : Env) (src : Expr) (family : Nat) (arms : List (Pattern × Expr))
    (out : MonoTy) (okay : header env family arms = true)
    (initial : Typing env src (.nominal family))
    (typed : ArmsTyping env.enums (env.locals.map Binding.signature) (.nominal family) arms out) :
    Typing env (.caseE src arms) out :=
  localTypingOfArms env _ src family arms out okay initial typed

theorem covered_relabel_bodies {enums : List EnumDecl} {input : MonoTy}
    {before after : List (Pattern × Expr)}
    (same : after.map Prod.fst = before.map Prod.fst)
    (cover : CoveredHeader enums input before) : CoveredHeader enums input after := by
  have transfer (a : Pattern × Expr) (member : a ∈ before) :
      ∃ b ∈ after, b.1 = a.1 := by
    have wanted : a.1 ∈ before.map Prod.fst := List.mem_map.mpr ⟨a,member,rfl⟩
    rw [← same] at wanted
    exact List.mem_map.mp wanted
  rcases cover with ⟨a,inA,default⟩ | ⟨f,d,eq,found,tags⟩
  · obtain ⟨b,inB,pat⟩ := transfer a inA
    exact Or.inl ⟨b,inB,by rwa [pat]⟩
  · refine Or.inr ⟨f,d,eq,found,?_⟩
    intro t valid
    obtain ⟨a,inA,seen⟩ := tags t valid
    obtain ⟨b,inB,pat⟩ := transfer a inA
    exact ⟨b,inB,by rwa [pat]⟩

private theorem arm_at {enums : List EnumDecl} {ctx : List Binding} {input out : MonoTy}
    {arms : List (Pattern × Expr)} (typed : ArmsTyping enums ctx input arms out)
    (arm : Pattern × Expr) (member : arm ∈ arms) :
    ∃ vals, Matches enums input arm.1 vals ∧ LocalTyping enums (vals.map Binding.mono ++ ctx) arm.2 out := by
  induction arms with
  | nil => simp at member
  | cons any rest ih =>
    cases typed with
    | cons fits head tail =>
      rcases List.mem_cons.mp member with eq | later
      · cases eq
        exact ⟨_,fits,head⟩
      · exact ih tail later

theorem input_family {env : Env} {ctx : List Binding} {input out : MonoTy}
    {arms : List (Pattern × Expr)} (family : Nat) (found : header env family arms = true)
    (actual : ArmsTyping env.enums ctx input arms out) : input=.nominal family := by
  obtain ⟨test,_⟩ := Bool.and_eq_true_iff.mp found
  obtain ⟨⟨pat,e⟩,inside,seen⟩ := List.any_eq_true.mp test
  obtain ⟨vals,matching,_⟩ := arm_at actual (pat,e) inside
  cases pat with
  | wildcard => simp [tagged] at seen
  | bind => simp [tagged] at seen
  | ctor f tag arity =>
    have same : f=family := by simpa [tagged] using seen
    subst f
    exact matching.1

theorem scoped_arm {env : Env} {ctx : List Binding} {family : Nat} {out : MonoTy} {arms : List (Pattern × Expr)}
    (actual : ArmsTyping env.enums ctx (.nominal family) arms out)
    (pat : Pattern) (body : Expr) (inside : (pat,body) ∈ arms) (codes : TypeRow)
    (built : plan env family pat = some codes) :
    LocalTyping env.enums ((types codes).map Binding.mono ++ ctx) body out := by
  obtain ⟨vals,rel,bodyProof⟩ := arm_at actual (pat,body) inside
  have eq := matches_unique env family pat vals (types codes) rel (plan_matches env family pat codes built)
  subst vals
  exact bodyProof

theorem covered_arm {env : Env} {family : Nat} {out : MonoTy} {arms : List (Pattern × Expr)}
    (actual : ArmsTyping env.enums (env.locals.map Binding.signature) (.nominal family) arms out)
    (pat : Pattern) (body : Expr) (inside : (pat,body) ∈ arms) (codes : TypeRow)
    (built : plan env family pat = some codes) :
    Typing (extend env codes) body out := by
  obtain ⟨vals,rel,bodyProof⟩ := arm_at actual (pat,body) inside
  have eq := matches_unique env family pat vals (types codes) rel (plan_matches env family pat codes built)
  subst vals
  exact (scope_iff _ _ _ _).mp bodyProof

end Yulang.Goal.ClosedCase

