def f(x: Int) -> Int:
    return x


def f(out x: Int):
    x = 1


def main():
    print(f(), f(7))
