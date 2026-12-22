def f(c: Bool):
    var a = 1
    var b = 2
    ref r = a if c else b
    a += 10
    b += 20
    print(r)


def main():
    f(True)
    print("--")
    f(False)
