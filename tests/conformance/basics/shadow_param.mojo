def f(x: Int, c: Bool):
    if c:
        var x = 2
        print("in", x)
    print("out", x)


def main():
    f(1, True)
