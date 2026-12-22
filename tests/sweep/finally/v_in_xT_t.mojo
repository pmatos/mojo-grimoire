def take(var a: Int):
    print("take", a)


def f() -> Int:
    var x: Int = 1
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
