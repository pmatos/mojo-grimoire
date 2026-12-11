def f(c: Bool):
    var x = 1
    var y = 5
    ref r = x
    if c:
        ref r = y
        print("in", r)
    print("out", r)


def main():
    f(True)
