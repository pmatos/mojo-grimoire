def f(c: Bool):
    var a = 1
    ref r = a if c else 2
    print(r)


def main():
    f(True)
    print("--")
    f(False)
