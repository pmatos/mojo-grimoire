def f(a: Bool, b: Int):
    print(a, b)


def main():
    var a = 3
    f(a == 3, b=1)
    f(b=1, a=a == 3)
