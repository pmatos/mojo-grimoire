def inc(x: Int) -> Int:
    return x + 1

def dec(y: Int) -> Int:
    return y - 1

def run(mut g: List[List[def(y: Int) thin -> Int]]):
    print(g[0][0](3))
    g[0][0] = dec

def main():
    var h: List[List[def(x: Int) thin -> Int]] = [[inc]]
    run(h)
    print(h[0][0](4))
