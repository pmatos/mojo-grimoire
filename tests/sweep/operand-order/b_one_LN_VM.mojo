struct T(ImplicitlyCopyable):
    var n: Int

    def __init__(out self, n: Int):
        self.n = n

    def __deinit__(deinit self):
        print("del", self.n)


def f(a: List[Int], var b: T):
    print("call")


def main():
    var t1 = T(1)
    f([t1.n, 0], t1^)
    print("end")
