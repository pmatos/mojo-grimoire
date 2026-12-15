@fieldwise_init
struct Inner(Copyable, Movable):
    var xs: List[Int]
    def get(ref self) -> ref [self] List[Int]:
        return self.xs
@fieldwise_init
struct In(Copyable, Movable):
    var inner: Inner
@fieldwise_init
struct W(Copyable, Movable):
    var a: In
    var b: In
def f(ref w: W) -> ref [w] In:
    return w.a
def main():
    var w = W(In(Inner([1])), In(Inner([2])))
    ref l = f(w)
    ref m = l.inner.get()
    ref e = m[0]
    w = W(In(Inner([5])), In(Inner([6])))
    print(e)
