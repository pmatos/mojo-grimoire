@fieldwise_init
struct W(Copyable, Movable):
    var x: List[Int]

def f(ref a: W) -> ref [a] List[Int]:
    return a.x

def main():
    var w = W([1])
    ref l = f(w)
    ref r = l[0]
    w = W([5])
    print(r)
