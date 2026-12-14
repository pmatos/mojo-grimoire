def inc(x: Int) -> Int:
    return x + 1

def dec(x: Int) -> Int:
    return x - 1

def apply(f: def(x: Int) thin -> Int) -> Int:
    return f(1)

def apply2(f: def(Int) thin -> Int) -> Int:
    return f(2)

def run(mut g: def(def(Int) thin -> Int) thin -> Int) -> Int:
    return g(inc)

def main():
    var h = apply
    print(run(h))
