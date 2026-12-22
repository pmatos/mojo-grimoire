def f(c: Bool):
    var a = 1
    var b = 2
    ref r = a if c else b
    r += 5
    print(a, b)


def main():
    f(True)
    print("--")
    f(False)
