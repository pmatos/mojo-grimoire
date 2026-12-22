struct T(ImplicitlyCopyable, RegisterPassable):
    var n: Int

    def __init__(out self, n: Int):
        self.n = n

    def __deinit__(deinit self):
        print("del", self.n)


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
