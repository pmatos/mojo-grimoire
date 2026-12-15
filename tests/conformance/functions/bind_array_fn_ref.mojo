def inc(x: Int) -> Int:
    return x + 1

def apply(fs: Array[def(Int) thin -> Int, 1]) -> Int:
    return fs[0](5)

def run(ref g: def(Array[def(x: Int) thin -> Int, 1]) thin -> Int):
    print(g([inc]))

def main():
    var h = apply
    run(h)
