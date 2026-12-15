@fieldwise_init
struct W(Copyable, Movable):
    var x: List[Int]
    var y: List[Int]
def f(mut a: W) -> ref [a] List[Int]:
    return a.x
def g2(ref i: Int) -> ref [i] Int:
    return i
def main():
    var w = W([1, 2], [3])
    ref l = f(w)
    ref m = g2(l[0])
    l.append(5)
    print(m)
