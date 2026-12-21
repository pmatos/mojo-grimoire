def f(c: Bool):
    var o: Optional[Int] = 3 if c else None
    print(o)


def main():
    f(True)
    f(False)
