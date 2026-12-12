@fieldwise_init
struct H(Copyable, Movable):
    var f: def(var Int) thin -> Int

def inc(x: Int) -> Int:
    return x + 1

def dbl(x: Int) -> Int:
    return x * 2

def main():
    var h = H(inc)
    h.f = dbl
    print(h.f(3))
