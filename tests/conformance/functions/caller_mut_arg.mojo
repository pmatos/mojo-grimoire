def inc(x: Int) -> Int:
    return x + 1

def apply(mut g: def(Int) thin -> Int) -> Int:
    return g(1)

def main():
    var g = inc
    print(apply(g))
