def inc(x: Int) -> Int:
    return x + 1

def apply(f: def(x: Int) thin -> Int) -> Int:
    return f(1)

def run(g: def(def(Int) thin -> Int) thin -> Int) -> Int:
    return g(inc)

def run(g: def(def(Int) thin -> Int) thin raises -> Int) -> Int:
    return 10

def main():
    print(run(apply))
