def f(a: Int, b: Int = 4):
    print(a, b)


def main():
    var g: def(a: Int, b: Int) thin -> None = f
    g(a=2)
