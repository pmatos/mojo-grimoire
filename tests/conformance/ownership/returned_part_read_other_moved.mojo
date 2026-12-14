@fieldwise_init
struct B(Copyable, Movable):
    var c: List[Int]
@fieldwise_init
struct B2(Copyable, Movable):
    var d: List[Int]
    var e: List[Int]
@fieldwise_init
struct In(Copyable, Movable):
    var xs: List[Int]
    var b: B
@fieldwise_init
struct W(Copyable, Movable):
    var a: In
    var b: B2
def f(mut w: W) -> ref [w] In:
    return w.a
def main():
    var w = W(In([1, 2], B([3])), B2([4], [5]))
    ref l = f(w)
    var t = w.a.xs^
    print(len(l.b.c))
    w.a.xs = t^
