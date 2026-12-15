@fieldwise_init
struct W(Copyable, Movable):
    var x: List[Int]

def f(mut a: W) -> ref [a] List[Int]:
    return a.x

def bump(mut w: W) -> Int:
    w.x.append(1)
    return 7

def main():
    var w = W([1])
    f(w)[0] = bump(w)
    print(w.x[0])
