@fieldwise_init
struct In(Copyable, Movable):
    var xs: List[Int]
@fieldwise_init
struct W(Copyable, Movable):
    var a: In
    var b: In
def f(mut w: W) -> ref [w] In:
    return w.a
def main():
    var w = W(In([1]), In([2]))
    ref l = f(w)
    ref e = w.a.xs[0]
    l.xs.append(4)
    print(e)
