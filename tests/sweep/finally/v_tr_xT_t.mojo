@fieldwise_init
struct T(ImplicitlyCopyable):
    var n: Int


def take(var a: T):
    print("take", a.n)


def f() -> T:
    var x: T = T(1)
    try:
        print("try")
        return x^
    finally:
        print("fin")
        take(x^)


def main():
    var g = f()
    print("got", g.n)
    print("end")
