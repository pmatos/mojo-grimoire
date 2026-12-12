def inc(x: Int) -> Int:
    return x + 1

def apply(fs: Array[def(x: Int) thin -> Int, 1]) -> Int:
    return fs[0](1)

def main():
    var h: def(Array[def(y: Int) thin -> Int, 1]) thin -> Int = apply
    var fs: Array[def(y: Int) thin -> Int, 1] = [inc]
    print(h(fs))
