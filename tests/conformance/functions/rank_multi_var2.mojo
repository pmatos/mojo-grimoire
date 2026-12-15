def inc(x: Int) -> Int:
    return x + 1

def run(g0: def(Int) thin -> Int, var g1: Int, var g2: Int) -> Int:
    return 1

def run(g0: def(Int) thin raises -> Int, g1: Int, g2: Int) -> Int:
    return 2

def main():
    var i = 3
    print(run(inc, i, i))
