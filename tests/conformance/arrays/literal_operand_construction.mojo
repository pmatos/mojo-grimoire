@fieldwise_init
struct Pair(Movable):
    var a: Array[Int, 1]
    var b: List[Int]


@fieldwise_init
struct Inner(Movable):
    var n: Int


@fieldwise_init
struct Wrap(Movable):
    var a: Array[Int, 1]
    var b: Inner


def main():
    var b: List[Int] = [1]
    var p = Pair([b[0]], b^)
    print(p.a, p.b)
    var x = Inner(2)
    var w = Wrap([x.n], x^)
    print(w.a, w.b.n)
