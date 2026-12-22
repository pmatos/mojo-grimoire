def f(c: Bool):
    if c:
        var a, b = (1, 2)
        print(a, b)
    var a, b = (3, 4)
    print(a, b)


def main():
    f(True)
