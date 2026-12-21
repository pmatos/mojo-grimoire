def f(a: Int, b: Int):
    print(a, b)


def main():
    var g: def(Int, Int) thin -> None = f
    g(1, 2)
    g(a=1, b=2)
