def inc(x: Int) -> Int:
    return x + 1

def apply(fs: List[def(Int) thin -> Int]) -> Int:
    return fs[0](5)

def run(ref g: def(List[def(x: Int) thin -> Int]) thin -> Int):
    print(g([inc]))

def main():
    var h = apply
    run(h)
