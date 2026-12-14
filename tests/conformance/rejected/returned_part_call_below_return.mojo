@fieldwise_init
struct In(Copyable, Movable):
    var xs: List[Int]
@fieldwise_init
struct W(Copyable, Movable):
    var a: In
    var b: In
def f(ref w: W) -> ref [w] In:
    return w.a
def g(ref i: List[Int]) -> ref [i] List[Int]:
    return i
def h(ref w: W) -> ref [w] Int:
    ref l = f(w)
    ref m = g(l.xs)
    return m[0]
def main():
    var w = W(In([1]), In([2]))
    print(h(w))
