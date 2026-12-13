def inc(x: Int) -> Int:
    return x + 1

def apply(g: def(Int) thin -> Int) -> Int:
    return g(1)

def apply(g: def(var Int) thin -> Int) -> Int:
    return 3

def main():
    var g = inc
    print(apply(g))
