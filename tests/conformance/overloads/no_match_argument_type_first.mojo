def g(x: Int) -> Int:
    return x

def k(l: Int) -> Int:
    return 1

def k(x: Bool) -> Int:
    return 2

def main():
    print(k(g(True)))
