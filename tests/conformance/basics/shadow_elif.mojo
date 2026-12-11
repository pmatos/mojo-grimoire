def f(k: Int):
    var x = 0
    if k == 1:
        var x = 1
        print("one", x)
    elif k == 2:
        var x = 2
        print("two", x)
    else:
        print("other", x)
    print("out", x)


def main():
    f(1)
    f(2)
    f(3)
