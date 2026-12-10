def f(x: Int, mut y: Int):
    y = x


def f(x: Bool, mut y: Int):
    y = 9


def main():
    var a = 0
    f(4, a)
    print(a)
    f(True, a)
    print(a)
    f(1, 2)
