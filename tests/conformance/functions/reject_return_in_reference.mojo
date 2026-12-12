def f() -> Int:
    return 1


def g(ref x: Int) -> ref [x] Int:
    return f


def main():
    var n = 1
    print(g(n))
