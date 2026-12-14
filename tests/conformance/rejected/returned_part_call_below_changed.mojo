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
def reset(mut w: W):
    w = W(In([7]), In([8]))
def main():
    var w = W(In([1]), In([2]))
    ref l = f(w)
    ref m = g(l.xs)
    ref e = m[0]
    reset(w)
    print(e)
