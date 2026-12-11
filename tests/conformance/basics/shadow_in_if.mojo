def f(c: Bool):
    var x = 1
    if c:
        var x = 2
        print("in", x)
    print("out", x)


def main():
    f(True)
    f(False)
