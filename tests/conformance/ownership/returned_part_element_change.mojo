@fieldwise_init
struct W(Copyable, Movable):
    var x: List[Int]
    var y: List[Int]
def f(mut a: W) -> ref [a] List[Int]:
    return a.x
def r(ref a: W) -> ref [a] List[Int]:
    return a.x
def main():
    var w = W([1, 2], [3])
    ref l = f(w)
    ref e = l[0]
    l[1] = 5
    print(e)
