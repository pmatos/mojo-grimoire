struct T(ImplicitlyCopyable):
    var n: Int
    var z: Int

    def __init__(out self, n: Int):
        self.n = n
        self.z = 0

    def __deinit__(deinit self):
        print("del", self.n)


def peek(t: T) -> Int:
    print("peek", t.n)
    return t.n


def f(a: Int, b: Int):
    print("call")


def main():
    var t1 = T(1)
    var t2 = T(2)
    var n = 7
    f(n[t1.z], peek(t2))
    print("end")
