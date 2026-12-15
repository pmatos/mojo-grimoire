def inc(x: Int) -> Int:
    return x + 1

def run(g: def(y: Int) thin -> Int) -> Int:
    return 1

def run(g: def(x: Int) thin raises -> Int) -> Int:
    return 2

def main():
    var h = inc
    print(run(h))
