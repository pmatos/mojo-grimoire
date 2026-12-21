def f(a: Int, b: Int):
    print(a, b)


def h(g: def(x: Int, y: Int) thin -> None):
    g(y=1, x=2)


def main():
    h(f)
