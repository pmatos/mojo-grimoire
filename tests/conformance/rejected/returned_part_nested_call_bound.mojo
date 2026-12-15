@fieldwise_init
struct W(Copyable, Movable):
    var x: List[Int]
    var y: List[Int]
def r(ref a: W) -> ref [a] List[Int]:
    return a.x
def g2(ref i: Int) -> ref [i] Int:
    return i
def main():
    var w = W([1, 2], [3])
    ref m = g2(r(w)[0])
    w = W([5], [6])
    print(m)
