def f(a: Int, *, b: Int):
    print(a, b)


def main():
    var g: def(x: Int, *, b: Int) thin -> None = f
    g(b=1, x=2)
