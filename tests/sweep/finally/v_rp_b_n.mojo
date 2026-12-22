struct T(ImplicitlyCopyable, RegisterPassable):
    var n: Int

    def __init__(out self, n: Int):
        self.n = n

    def __deinit__(deinit self):
        print("del", self.n)


def f() -> T:
    var y: T = T(1)
    ref x = y
    try:
        print("try")
        return x
    finally:
        print("fin")


def main():
    var g = f()
    print("got", g.n)
    print("end")
