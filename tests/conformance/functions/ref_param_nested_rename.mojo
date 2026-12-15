def inc(x: Int) -> Int:
    return x + 1

def apply(f: def(x: Int) thin -> Int) -> Int:
    return f(1)

def run(ref g: def(def(Int) thin -> Int) thin -> Int) -> Int:
    return g(inc)

def main():
    var h = apply
    print(run(h))
