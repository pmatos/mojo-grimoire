def f(a: Int, *, b: Int):
    print(a, b)


def main():
    var g: def(x: Int, *, c: Int) thin -> None = f
    g(c=1, x=2)
