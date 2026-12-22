def f(c: Bool):
    var a: Optional[Int] = 1
    var b = 2
    (a if c else b) = None
    print(a)


def main():
    f(True)
    print("--")
    f(False)
