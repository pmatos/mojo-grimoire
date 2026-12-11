def f(c: Bool):
    var x = 1
    if c:
        var x = True
        print("in", x)
    else:
        var x = 3
        print("else", x)
    print("out", x)


def main():
    f(True)
    f(False)
