def f(x: Int):
    if True:
        var x = 3
        x += 1
        print("in", x)
    print("out", x)


def main():
    f(1)
