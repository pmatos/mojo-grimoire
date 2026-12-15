@fieldwise_init
struct W(Copyable, Movable):
    var x: List[Int]
    var y: List[Int]
def g(mut a: W) -> ref [a] List[Int]:
    return a.x
def main():
    var w = W([1], [2])
    ref l = g(w)
    ref e = l[0]
    l = [7]
    print(e)
