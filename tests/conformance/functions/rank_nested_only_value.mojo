def apply(f: def(x: Int) thin -> Int) -> Int:
    return f(1)

def run(g: def(f: def(x: Int) thin -> Int) thin -> Int) -> Int:
    return 1

def run(g: def(f: def(y: Int) thin -> Int) thin -> Int) -> Int:
    return 2

def main():
    var h = apply
    print(run(h))
