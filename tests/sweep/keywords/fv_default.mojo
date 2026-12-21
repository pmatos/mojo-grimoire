def f(a: Int, b: Int = 4):
    print(a, b)


def main():
    var g = f
    g(a=2)
