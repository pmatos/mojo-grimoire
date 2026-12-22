def f(c: Bool):
    var x = 1
    var y = 2
    (x if c else y) += 5
    print(x, y)


def main():
    f(True)
    print("--")
    f(False)
