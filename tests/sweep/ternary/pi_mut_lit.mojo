def f(c: Bool):
    var x = 1
    x = x if c else 2
    print(x)


def main():
    f(True)
    print("--")
    f(False)
