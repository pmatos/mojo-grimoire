@fieldwise_init
struct W(Copyable, Movable):
    var x: List[Int]
    var y: List[Int]
def r(ref a: W) -> ref [a] List[Int]:
    return a.x
def g2(ref i: Int) -> ref [i] Int:
    return i
def h(ref a: W) -> ref [a] Int:
    return g2(r(a)[0])
def main():
    var w = W([1, 2], [3])
    print(h(w))
