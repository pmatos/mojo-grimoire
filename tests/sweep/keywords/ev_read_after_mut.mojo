def ch(mut x: Int) -> Int:
    x += 1
    return x


def f(a: Int, b: Int):
    print("call", a, b)


def main():
    var x = 1
    f(b=x, a=ch(x))
    f(b=ch(x), a=x)
    f(x, ch(x))
    f(ch(x), x)
