def take(var a: Bool):
    print("take", a)


def f() -> Bool:
    var x: Bool = True
    try:
        print("try")
        return x^
    finally:
        print("fin")
        take(x^)


def main():
    var g = f()
    print("got", g)
    print("end")
