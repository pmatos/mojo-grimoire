def g() -> Int:
    print("g")
    return 7


def f(z: Int = g()) -> Int:
    return z


def main():
    print("start")
    print(f())
    print(f())
    print(f(1))
