def f(x: Int) raises -> Int:
    return x + 1

def f(x: Bool) -> Int:
    return 7

def main():
    print(f(True))
