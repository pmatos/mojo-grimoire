struct T(ImplicitlyCopyable):
    var n: Int

    def __init__(out self, n: Int):
        self.n = n

    def __deinit__(deinit self):
        print("del", self.n)


def main():
    var o = Optional[T](T(1))
    var w = o.or_else(T(8))
    print("end", w.n)
