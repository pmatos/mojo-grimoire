def f(c: Bool):
    var a: Optional[Int] = 3
    var o = a if c else None
    print(o)


def main():
    f(True)
    f(False)
