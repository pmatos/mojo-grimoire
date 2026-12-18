@fieldwise_init
struct W(Copyable, Movable):
    var x: List[Int]
    var k: Int
def f(ref a: W) -> ref [a] List[Int]:
    return a.x
def main():
    var w = W([1], 0)
    ref r = f(w)[0]
    w.k = 5
    print(r)
