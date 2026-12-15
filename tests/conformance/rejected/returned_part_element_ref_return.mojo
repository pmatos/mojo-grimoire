@fieldwise_init
struct W(Copyable, Movable):
    var x: List[Int]
    var y: List[Int]
def f(mut a: W) -> ref [a] List[Int]:
    return a.x
def r(ref a: W) -> ref [a] List[Int]:
    return a.x
def g(ref a: W) -> ref [a] Int:
    ref e = r(a)[0]
    return e
def main():
    var w = W([1], [2])
    print(g(w))
