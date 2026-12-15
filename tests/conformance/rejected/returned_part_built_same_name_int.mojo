@fieldwise_init
struct B(Copyable, Movable):
    var c: List[Int]
@fieldwise_init
struct In(Copyable, Movable):
    var xs: List[List[Int]]
    var b: B
@fieldwise_init
struct W(Copyable, Movable):
    var a: In
    var xs: Int
def f(mut w: W) -> ref [w] In:
    return w.a
def idl(ref x: List[Int]) -> ref [x] List[Int]:
    return x
def idll(ref x: List[List[Int]]) -> ref [x] List[List[Int]]:
    return x
def ml(mut q: List[Int]):
    q.append(5)
def mll(mut q: List[List[Int]]):
    q.append([5])
def two(mut p: List[Int], mut q: List[Int]):
    p.append(1)
    q.append(2)
def one(mut p: List[Int], q: List[Int]):
    p.append(len(q))
def grow(mut b: List[Int]) -> List[Int]:
    b.append(1)
    return [len(b)]
def main():
    var w = W(In([[1, 2], [3]], B([4])), 7)
    ref l = f(w)
    l.xs[0][0] = len(grow(idl(l.xs[0])))
    print(w.a.xs[0][0])
