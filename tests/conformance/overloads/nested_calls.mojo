def f(x: Int) -> Int:
    return 1
def f(x: Bool) -> Int:
    return 2
def g(x: Int) -> Int:
    return 3
def g(x: Bool) -> Int:
    return 4
def main():
    print(g(f(True)))
