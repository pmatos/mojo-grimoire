struct T(ImplicitlyCopyable):
    var n: Int

    def __init__(out self, n: Int):
        self.n = n

    def __deinit__(deinit self):
        print("del", self.n)


def peek(t: T) -> Int:
    print("peek", t.n)
    return t.n


def f(a: List[Int], b: Int):
    print("call")


def main():
    var t1 = T(1)
    var t2 = T(2)
    f([t1.n, 0], peek(t2))
    print("end")
