def f(a: Int, *, b: Int):
    print(a, b)


def main():
    var g: def(x: Int, c: Int) thin -> None = f
    g(1, 2)
