def inc(x: Int) -> Int:
    return x + 1

def apply(f: def(x: Int) thin -> Int) -> Int:
    return f(1)

def apply2(f: def(Int) thin -> Int) -> Int:
    return f(2)

def pick(ref a: def(f: def(x: Int) thin -> Int) thin -> Int) -> ref [a] def(f: def(x: Int) thin -> Int) thin -> Int:
    return a

def run(ref g: def(def(Int) thin -> Int) thin -> Int) -> Int:
    return g(inc)

def main():
    var h = apply
    print(run(pick(h)))
