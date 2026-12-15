def inc(x: Int) -> Int:
    return x + 1

def run(g0: def(Int) thin raises -> Int, g1: def(Int) thin -> Int, g2: def(Int) thin -> Int) -> Int:
    return 1

def run(g0: def(Int) thin -> Int, g1: def(Int) thin raises -> Int, g2: def(Int) thin raises -> Int) -> Int:
    return 2

def main():
    print(run(inc, inc, inc))
