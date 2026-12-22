@fieldwise_init
struct T(ImplicitlyCopyable):
    var n: Int

    def __deinit__(deinit self):
        print("del", self.n)


def f() -> T:
    var x: T = T(1)
    try:
        print("try")
        return x^
    finally:
        print("fin")
        x = T(9)
        print("read", x.n)


def main():
    var g = f()
    print("got", g.n)
    print("end")
