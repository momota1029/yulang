pub effect storage<a,b>
  fun put(x : a) : ()
  fun get() : b

pub fun work(x) {
  put(x)
  val v : int = get()
  v
}
pub fun fixed(action) {
  with handler
    fun put(v) { () }
    fun get() { 1 }
  action()
}
pub fun ignore-write(x) { fixed(fn(){ work(x) }) }

pub fun saved(action) {
  var n := 0
  with handler
    fun put(v) { n := v }
    fun get() { n }
  action()
}
pub fun read-back(x) { saved(fn(){ work(x) }) }
pub fun main() {
  println(ignore-write("ok"))
  println(read-back(42))
}
