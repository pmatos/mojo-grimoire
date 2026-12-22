@fieldwise_init
struct T(ImplicitlyCopyable):
    var n: Int

    def __deinit__(deinit self):
        print("del", self.n)


def f(var x: T) -> T:
    try:
        print("try")
        return x^
    finally:
        print("fin")
        x = T(9)
        print("read", x.n)


def main():
    var g = f(T(1))
    print("got", g.n)
    print("end")
