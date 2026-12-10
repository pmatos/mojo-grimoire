def f(mut k: Int):
    k += 1


def f(mut k: Bool):
    k = not k


def main():
    var a = 1
    var b = False
    f(a)
    f(b)
    print(a, b)
