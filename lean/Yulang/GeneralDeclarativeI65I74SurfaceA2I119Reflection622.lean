import Yulang.GeneralDeclarativeI65I74SurfaceA2I119FixtureData622
namespace Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119
set_option maxRecDepth 18000
set_option maxHeartbeats 1800000
def charStarts (s p : String) : Bool := s.toList.take p.toList.length == p.toList
theorem starts_reflect (s p : String) : s.startsWith p = charStarts s p := by
  apply Bool.eq_iff_iff.mpr
  constructor
  · intro h; exact beq_iff_eq.mpr ((List.prefix_iff_eq_take.mp (String.startsWith_string_iff.mp h)).symm)
  · intro h; exact String.startsWith_string_iff.mpr (List.prefix_iff_eq_take.mpr (beq_iff_eq.mp h).symm)
theorem one_drop_reflect (s : String) : (s.drop 1).toString = String.ofList (s.toList.drop 1) := by
  apply String.toList_injective
  change (s.drop 1).copy.toList = (String.ofList (s.toList.drop 1)).toList
  rw [String.toList_copy_drop,String.toList_ofList]

def parseRhsKernel (s : String) : Option Rhs :=
  if charStarts s "'" then do return .outVar (← ident (String.ofList (s.toList.drop 1)))
  else do return .named (← ident s)
theorem parseRhs_reflect (s : String) : parseRhs s = parseRhsKernel s := by
  simp only [parseRhs, parseRhsKernel, starts_reflect, one_drop_reflect] <;> rfl

def parseClauseKernel (s : String) : Option Clause := do
  let s ← unframe s "    where '" ")"
  let (x,s) ← split2 s ": "
  let (r,s) ← split2 s "("
  let (o,e) ← split2 s " = "
  return ⟨← ident x, ← ident r, ← ident o, ← parseRhsKernel e⟩
theorem parseClause_reflect (s : String) : parseClause s = parseClauseKernel s := by
  simp only [parseClause, parseClauseKernel, parseRhs_reflect] <;> rfl

def parseImplKernel (h : String) (ls : List String) : Option Row := do
  let h ← unframe h "impl " ":"
  let r ← ident ((splitAll h " ").headD "")
  let head ← parseHead (← unframe h (r ++ " ") "")
  let ws := ls.takeWhile (fun x => charStarts x "    where ")
  if ws.length > 2 then none else
    let cs ← ws.mapM parseClauseKernel
    let (o,m) ← match ls.drop ws.length with
      | [m] => some (none,m)
      | [a,m] => do
          let (k,v) ← split2 (← unframe a "    type " "") " = "
          some (some (← ident k,← parseRhsKernel v),m)
      | _ => none
    let (m,b) ← splitFirst (← unframe m "    our x." "") " u = "
    return .impl ⟨r,head,cs,o,← ident m,← parseBody b⟩
theorem parseImpl_reflect (h : String) (ls : List String) : parseImpl h ls = parseImplKernel h ls := by
  have clauseFn : parseClause = parseClauseKernel := funext parseClause_reflect
  simp only [parseImpl, parseImplKernel, starts_reflect, parseRhs_reflect, clauseFn] <;> rfl

def parseBlockKernel (s : String) : Option (List Row) := do
  match splitAll s "\n" with
  | [] => none
  | h :: ls =>
    if charStarts h "role " then return [← parseRole h ls]
    else if charStarts h "impl " then return [← parseImplKernel h ls]
    else if charStarts h "enum " && ls.isEmpty then
      let (n,t) ← split2 (← unframe h "enum " "") " = "
      return [.enum (← ident n) (← ident t)]
    else if charStarts h "my " then (h :: ls).mapM parseCall else none

/-- The final two calls share a source block. Older rows keep one blank
line between declarations, in the canonical source format. -/
theorem parseBlock_reflect (s : String) : parseBlock s = parseBlockKernel s := by
  simp only [parseBlock, parseBlockKernel, starts_reflect, parseImpl_reflect] <;> rfl

theorem enum_block_reflect622 : parseBlock "enum seed = one" = some [.enum "seed" "one"] := by
  rw [parseBlock_reflect]
  rfl
theorem pair_block_reflect622 :
    parseBlock "impl PairLabel (list 'a):\n    where 'a: LeftLabel(out = 'x)\n    where 'a: RightLabel(out = azure)\n    type out = 'x\n    our x.make_ready u = rose::one" = some [.impl pairImpl] := by
  rw [parseBlock_reflect]
  rfl
end Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119
