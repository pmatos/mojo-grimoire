@fieldwise_init
struct W(Copyable, Movable):
    var x: List[Int]
    var y: List[Int]
def f(mut a: W) -> ref [a] List[Int]:
    return a.x
def r(ref a: W) -> ref [a] List[Int]:
    return a.x
def pick(ref a: W, ref b: List[Int]) -> ref [a, b] List[Int]:
    if len(b) > 5:
        return b
    return a.x
def main():
    var w = W([1], [2])
    var v: List[Int] = [3]
    ref l = pick(w, v)
    ref e = w.y[0]
    l[0] = 9
    print(e)
