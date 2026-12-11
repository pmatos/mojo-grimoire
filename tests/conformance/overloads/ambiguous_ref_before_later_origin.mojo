def main():
    var a = 1
    ref r = f(a, a + 1)
    print(r)


def f(ref x: Int, y: Int) -> ref [x] Int:
    return x


def f(ref x: Int, var y: Int) -> ref [x] Int:
    return x


def g(x: Int) -> ref [x] Int:
    return x
