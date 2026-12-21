def f(a: Int, /, b: Int):
    print(a, b)


def main():
    var g: def(a: Int, b: Int) thin -> None = f
    g(b=1, a=2)
