def inc(x: Int) -> Int:
    return x + 1

def dbl(x: Int) -> Int:
    return x * 2

@fieldwise_init
struct S(Copyable, Movable):
    var h: def(Int) thin -> Int
    var k: Int

def main():
    var s = S(inc, 3)
    print(s.h(2))
    s.h = dbl
    print(s.h(s.k))
