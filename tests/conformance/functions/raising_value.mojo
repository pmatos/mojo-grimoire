def inc(x: Int) -> Int:
    return x + 1

def boom(x: Int) raises -> Int:
    return x * 3

def main() raises:
    var g: def(Int) thin raises -> Int = inc
    print(g(1))
    g = boom
    print(g(2))
