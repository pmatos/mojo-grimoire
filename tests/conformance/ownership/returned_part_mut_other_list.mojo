@fieldwise_init
struct In(Copyable, Movable):
    var xs: List[Int]
@fieldwise_init
struct W(Copyable, Movable):
    var a: In
    var b: In
def f(mut w: W) -> ref [w] In:
    return w.a
def two(mut p: List[Int], mut q: List[Int]):
    p.append(1)
    q.append(2)
def main():
    var w = W(In([1]), In([2]))
    ref l = f(w)
    two(l.xs, w.b.xs)
    print(len(w.a.xs))
