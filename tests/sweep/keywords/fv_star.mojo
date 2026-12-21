def f(a: Int, *, b: Int):
    print(a, b)


def main():
    var g = f
    g(b=1, a=2)
    g(1, b=2)
