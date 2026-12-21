def f(c: Bool):
    var t = (1, 2) if c else (3, 4)
    print(t)


def main():
    f(True)
    f(False)
