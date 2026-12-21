def f(a: Int, b: Int):
    print(a, b)


def main():
    var c = True
    f(b=1 if c else 2, a=3 if not c else 4)
