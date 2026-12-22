def f(c: Bool):
    var a: Optional[Int] = 1
    var b = 2
    var z = a if c else b
    print(z)


def main():
    f(True)
    print("--")
    f(False)
