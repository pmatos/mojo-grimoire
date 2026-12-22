def f(c: Bool):
    var l = [1, 2]
    ref r = l[0] if c else l[1]
    print(r)


def main():
    f(True)
    print("--")
    f(False)
