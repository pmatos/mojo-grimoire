@fieldwise_init
struct In(Copyable, Movable):
    var xs: List[Int]
    var ys: List[Int]
@fieldwise_init
struct W(Copyable, Movable):
    var a: In
    var b: In
def f(ref w: W) -> ref [w] In:
    return w.a
def g(ref i: List[Int]) -> ref [i] List[Int]:
    return i
def main():
    var w = W(In([1], [2]), In([3], [4]))
    ref l = f(w)
    ref m = g(l.xs)
    ref e = m[0]
    w = W(In([5], [6]), In([7], [8]))
    print(e)
