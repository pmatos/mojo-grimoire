def inc(x: Int) -> Int:
    return x + 1

def apply(fs: List[def(Int) thin -> Int]) -> Int:
    return fs[0](5)

def other(fs: List[def(x: Int) thin -> Int]) -> Int:
    return fs[0](7)

def run(mut g: def(List[def(x: Int) thin -> Int]) thin -> Int):
    g = other

def main():
    var h = apply
    run(h)
    print(h([inc]))
