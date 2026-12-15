@fieldwise_init
struct In(Copyable, Movable):
    var xs: List[List[Int]]
    var ys: List[Int]
@fieldwise_init
struct W(Copyable, Movable):
    var a: In
    var b: In
def f(mut w: W) -> ref [w] In:
    return w.a
def build(b: List[Int]) -> List[Int]:
    return [len(b)]
def buildi(b: In) -> List[Int]:
    return [len(b.ys)]
def buildl(b: List[List[Int]]) -> List[Int]:
    return [len(b)]
def growi(mut b: In) -> List[Int]:
    b.xs.append([1])
    return [len(b.xs)]
def growl(mut b: List[List[Int]]) -> List[Int]:
    b.append([1])
    return [len(b)]
def grow(mut b: List[Int]) -> List[Int]:
    b.append(1)
    return [len(b)]
def id(ref b: List[List[Int]]) -> ref [b] List[List[Int]]:
    return b
def id1(ref b: List[Int]) -> ref [b] List[Int]:
    return b
def main():
    var w = W(In([[1], [2]], [3]), In([[4]], [5]))
    ref l = f(w)
    l.xs[0] = build(id1(l.xs[1]))
    print(len(w.a.xs[0]))
