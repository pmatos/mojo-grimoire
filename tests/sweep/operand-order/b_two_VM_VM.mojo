struct T(ImplicitlyCopyable):
    var n: Int

    def __init__(out self, n: Int):
        self.n = n

    def __deinit__(deinit self):
        print("del", self.n)


def f(var a: T, var b: T):
    print("call")


def main():
    var t1 = T(1)
    var t2 = T(2)
    f(t1^, t2^)
    print("end")
