@fieldwise_init
struct W(Copyable, Movable):
    var x: List[Int]
    var b: List[Int]

def f(ref a: W) -> ref [a] List[Int]:
    return a.x

def main():
    var w = W([1], [2])
    ref r = f(w)[0]
    w.x = [5]
    print(r == 1)
