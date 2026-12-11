def f(var x: Int):
    x += 1
    if x > 0:
        var x = x * 100
        print("in", x)
    print("out", x)


def main():
    f(1)
