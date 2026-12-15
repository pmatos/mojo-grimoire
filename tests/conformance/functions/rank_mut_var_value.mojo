def inc(x: Int) -> Int:
    return x + 1

def run(g: def(mut x: Int) thin -> Int) -> Int:
    return 1

def run(g: def(var x: Int) thin -> Int) -> Int:
    return 2

def main():
    var h = inc
    print(run(h))
