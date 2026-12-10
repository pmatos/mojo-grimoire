struct W(ImplicitlyCopyable):
    var n: Int

    def __init__(out self, n: Int):
        self.n = n

    def __invert__(self) -> Int:
        print("invRead", self.n)
        return self.n

    def __deinit__(deinit self):
        print("delW", self.n)


struct WV(Copyable):
    var n: Int

    def __init__(out self, n: Int):
        self.n = n

    def __invert__(var self) -> Int:
        print("invVar", self.n)
        return self.n + 200

    def __deinit__(deinit self):
        print("delWV", self.n)


@fieldwise_init
struct BW(ImplicitlyCopyable):
    var n: Int

    def __bool__(self) -> W:
        print("boolW", self.n)
        return W(self.n)


@fieldwise_init
struct BWV(ImplicitlyCopyable):
    var n: Int

    def __bool__(self) -> WV:
        print("boolWV", self.n)
        return WV(self.n)


def main():
    var s = BW(2)
    print(not s)
    print("mid")
    var b = BWV(3)
    print(not b)
    print("end")
