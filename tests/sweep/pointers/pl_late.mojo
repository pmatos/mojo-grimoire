def num(n: Int) -> Int:
    print("num", n)
    return n


def two(a: Int, b: Int):
    print("two", a, b)


def main():
    var x = 1
    var r = Pointer(to=x)
    two(r[], num(2))
