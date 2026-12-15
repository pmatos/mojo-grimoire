@fieldwise_init
struct In(Copyable, Movable):
    var xs: List[Int]
@fieldwise_init
struct W(Copyable, Movable):
    var a: In
    var b: In
def f(mut w: W) -> ref [w] In:
    return w.a
def g(mut i: List[Int]) -> ref [i] List[Int]:
    return i
def main():
    var w = W(In([1]), In([2]))
    ref l = f(w)
    ref m = g(l.xs)
    ref e = l.xs[0]
    m.append(5)
    print(e)
