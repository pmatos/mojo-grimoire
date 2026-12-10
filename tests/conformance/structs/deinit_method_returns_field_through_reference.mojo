struct C(ImplicitlyCopyable):
    var id: Int

    def __init__(out self, id: Int):
        self.id = id

    def __deinit__(deinit self):
        print("drop", self.id)


def same(ref x: C) -> ref [x] C:
    return x


def two(x: C, y: C):
    print("two", x.id, y.id)


struct W(Movable):
    var a: C
    var b: C

    def __init__(out self, var a: C, var b: C):
        self.a = a^
        self.b = b^

    def __deinit__(deinit self):
        print("wdrop")

    def get(deinit self) -> C:
        ref r = self.a
        print("mid")
        return r


def main():
    var w = W(C(1), C(2))
    var c = w^.get()
    print("got", c.id)
