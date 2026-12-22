def f(c: Bool, a: Int):
    var b = 2
    var z = a if c else b
    print(z)
    ref r = a if c else b
    print(r)


def main():
    f(True, 1)
