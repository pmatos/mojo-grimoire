struct S(ImplicitlyCopyable):
    var a: Optional[Int]
    var n: Int

    def __init__(out self, n: Int):
        self.a = None
        self.n = n

    def __deinit__(deinit self):
        print("del", self.n)


def f(p: S):
    var v = p
    print("end")


def main():
    f(S(1))
