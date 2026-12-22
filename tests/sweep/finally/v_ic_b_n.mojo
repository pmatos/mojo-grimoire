@fieldwise_init
struct T(ImplicitlyCopyable):
    var n: Int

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
