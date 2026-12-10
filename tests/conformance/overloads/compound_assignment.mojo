def f(k: Int) -> Int:
    return 1


def f(k: Bool) -> Int:
    return 2


def main():
    var x: Int = 3
    x += f(x == 3)
    print(x)
