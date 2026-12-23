pub effect ask
  ctl get() : int

pub fun compose(f,g,x) { f(g(x)) }
pub fun delayed(f,g,x) { f(fn(){ g(x) }) }
pub fun take(action) {
  with ctl get() 0
  action()
}
pub fun query(x) { get() }
pub fun local() { delayed(take,query,()) }
pub fun shielded() { delayed(take,fn(x){ mask<ask>{ query(x) } },()) }
pub fun outer(action) {
  with ctl get() 9
  action()
}
pub fun main() {
  println(outer(shielded))
  println(local())
}
