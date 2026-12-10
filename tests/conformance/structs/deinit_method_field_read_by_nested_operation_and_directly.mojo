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

    def consume(deinit self):
        print(self.a.id + self.b.id, self.b.id, self.a.id)
        print("mid")


def main():
    var w = W(C(1), C(2))
    w^.consume()
    print("end")
