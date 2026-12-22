@fieldwise_init
struct T(ImplicitlyCopyable):
    var n: Int


def take(var a: T):
    print("take", a.n)


def f(var x: T) -> T:
    try:
        print("try")
        return x^
    finally:
        print("fin")
        take(x^)


def main():
    var g = f(T(1))
    print("got", g.n)
    print("end")
