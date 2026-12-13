def inc(x: Int) -> Int:
    return x + 1

def dbl(x: Int) -> Int:
    return x * 2

def main():
    var g = inc
    print(g(1))
    g = dbl
    print(g(5))
    var h: def(Int) thin -> Int = inc
    print(h(10))
    h = g
    print(h(10))
