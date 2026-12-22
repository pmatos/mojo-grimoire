struct T(ImplicitlyCopyable, RegisterPassable):
    var n: Int

    def __init__(out self, n: Int):
        self.n = n

    def __deinit__(deinit self):
        print("del", self.n)


def f(mut x: T) -> T:
    try:
        print("try")
        return x^
    finally:
        print("fin")
        print("read", x.n)


def main():
    var a: T = T(1)
    var g = f(a)
    print("got", g.n)
    print("arg", a.n)
    print("end")
