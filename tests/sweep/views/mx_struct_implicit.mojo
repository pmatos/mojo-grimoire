struct T(ImplicitlyCopyable):
    var n: Int

    def __init__(out self, n: Int):
        print("new", n)
        self.n = n

    def __init__(out self, *, copy: Self):
        print("copy", copy.n)
        self.n = copy.n + 100

    def __deinit__(deinit self):
        print("del", self.n)


@fieldwise_init
struct H(ImplicitlyCopyable):
    var l: Array[Int, 2]
    var t: T

def tk(var h: H):
    print("tk", h.t.n)

def main():
    var h = H([1, 2], T(3))
    var a = h.l[1:]
    print("go")
    tk(h)
    print("mid")
    print(a)
    print("end")
