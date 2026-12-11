struct D(ImplicitlyCopyable):
    var id: Int

    def __init__(out self, id: Int):
        self.id = id

    def __deinit__(deinit self):
        print("dropD", self.id)


struct C(ImplicitlyCopyable):
    var id: Int
    var inner: D

    def __init__(out self, id: Int):
        self.id = id
        self.inner = D(id * 10)

    def __deinit__(deinit self):
        print("drop", self.id)


struct W(Movable):
    var a: C
    var b: C

    def __init__(out self, var a: C, var b: C):
        self.a = a^
        self.b = b^

    def __deinit__(deinit self):
        var i = 0
        while i < 2:
            print("loop", self.a.inner.id, i)
            i += 1
        print("after", self.b.id)


def main():
    var w = W(C(1), C(2))
    print("end")
