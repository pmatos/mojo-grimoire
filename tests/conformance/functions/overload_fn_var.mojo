def inc(x: Int) -> Int:
    return x + 1

def apply(g: def(var Int) thin -> Int) -> Int:
    return g(1)

def apply(g: Int) -> Int:
    return g

def main():
    print(apply(inc))
