@fieldwise_init
struct W(Copyable, Movable):
    var x: List[Int]

def f(ref a: W) -> ref [a] List[Int]:
    return a.x

def bump(mut w: W) -> Int:
    w.x.append(1)
    return 0

def main():
    var w = W([1])
    print(f(w)[0], bump(w))
