def f(ref x: Int, k: Int) -> ref [x] Int:
    return x


def f(ref x: Int, k: Bool) -> ref [x] Int:
    return x


def main():
    var a = 1
    ref r = f(a)
    print(r)
