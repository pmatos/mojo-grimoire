def f(c: Bool):
    var x: Int
    var y = 1
    (x if c else y) = 3
    print(y)


def main():
    f(True)
    print("--")
    f(False)
