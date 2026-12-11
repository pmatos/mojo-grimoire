def g(mut x: Int):
    if True:
        var x = 50
        x += 1
        print("in", x)
    x = 3


def main():
    var a = 1
    g(a)
    print("a", a)
