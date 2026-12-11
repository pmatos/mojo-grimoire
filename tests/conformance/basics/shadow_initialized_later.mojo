def f(c: Bool):
    var x = 0
    if True:
        var x: Int
        if c:
            x = 1
        else:
            x = 2
        print("in", x)
    print("out", x)


def main():
    f(True)
    f(False)
