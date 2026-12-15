def inc(x: Int) -> Int:
    return x + 1

def apply(f: def(x: Int) thin -> Int) -> Int:
    return f(1)

def apply2(f: def(Int) thin -> Int) -> Int:
    return f(2)

def pick(ref a: def(f: def(x: Int) thin -> Int) thin -> Int) -> ref [a] def(f: def(x: Int) thin -> Int) thin -> Int:
    return a

def run(mut g: def(def(Int) thin -> Int) thin -> Int):
    g = apply2

def main():
    var h = apply
    run(pick(h))
    print(h(inc))
