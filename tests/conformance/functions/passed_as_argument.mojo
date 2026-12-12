def inc(x: Int) -> Int:
    return x + 1

def apply(f: def(Int) thin -> Int, x: Int) -> Int:
    return f(x)

def twice(f: def(Int) thin -> Int, x: Int) -> Int:
    return apply(f, apply(f, x))

def main():
    print(apply(inc, 4))
    var g = inc
    print(twice(g, 4))
