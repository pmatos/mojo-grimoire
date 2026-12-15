@fieldwise_init
struct In(Copyable, Movable):
    var xs: List[Int]
    var ys: List[Int]
@fieldwise_init
struct W(Copyable, Movable):
    var a: In
    var b: In
def f(mut w: W) -> ref [w] In:
    return w.a
def two(mut p: List[Int], mut q: List[Int]):
    p.append(1)
    q.append(2)
def one(mut p: List[Int], q: List[Int]):
    p.append(len(q))
def take(var p: List[Int]):
    print(len(p))
def main():
    var w = W(In([1], [2]), In([3], [4]))
    ref l = f(w)
    two(l.xs, w.b.ys)
    print(len(w.a.xs), len(w.b.ys))
