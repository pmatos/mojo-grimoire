@fieldwise_init
struct In(Copyable, Movable):
    var xs: List[Int]
struct W(Movable):
    var arr: Array[List[In], 2]
    def __init__(out self):
        self.arr = [[In([1])], [In([2])]]
def f(mut w: W) -> ref [w] List[In]:
    return w.arr[0]
def two(mut p: In, mut q: In):
    p.xs.append(1)
    q.xs.append(2)
def main():
    var w = W()
    ref l = f(w)
    two(l[0], w.arr[0][0])
    print(len(w.arr[0][0].xs))
