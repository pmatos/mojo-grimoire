@fieldwise_init
struct W(Copyable, Movable):
    var x: List[Int]

def f(ref a: W) -> ref [a] List[Int]:
    return a.x

def bump(mut w: W):
    w.x.append(2)

def main():
    var w = W([1])
    ref r = f(w)[0]
    bump(w)
    print(r)
