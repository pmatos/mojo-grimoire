def inc(x: Int) -> Int:
    return x + 1

def dec(y: Int) -> Int:
    return y - 1

def run(mut g: Array[def(y: Int) thin -> Int, 1]):
    print(g[0](3))
    g[0] = dec

def main():
    var h: Array[def(x: Int) thin -> Int, 1] = [inc]
    run(h)
    print(h[0](4))
