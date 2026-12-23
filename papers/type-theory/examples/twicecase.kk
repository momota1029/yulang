pub fun twice(f,x) { f(f(x)) }
pub fun zero(x) { 0 }

pub fun direct() { zero(zero("seed")) }
pub fun same() { twice(zero,1) }

pub fun poly(f : forall<a> a -> int, x) { f(f(x)) }
pub fun mixed() { poly(zero,"seed") }

pub fun main() {
  println(direct())
  println(same())
  println(mixed())
}
