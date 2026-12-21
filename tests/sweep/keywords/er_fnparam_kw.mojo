def f(a: Int, b: Int):
    print(a, b)


def h(g: def(Int, Int) thin -> None):
    g(b=1, a=2)


def main():
    h(f)
