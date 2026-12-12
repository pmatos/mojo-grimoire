def inc(x: Int) -> Int:
    return x + 1

def apply(f: def(Int) thin -> Int, x: Int) -> Int:
    return f(x)

def main():
    print(apply(5, 4))
