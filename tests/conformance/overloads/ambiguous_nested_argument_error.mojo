def g(x: Int) -> Int:
    return x
def f(x: Int) -> Int:
    return 1
def f(var x: Int) -> Int:
    return 2
def main():
    print(f(f(g(1, 2))))
