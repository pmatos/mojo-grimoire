struct C(ImplicitlyCopyable):
    var id: Int

    def __init__(out self, id: Int):
        self.id = id

    def __deinit__(deinit self):
        print("drop", self.id)

    def eaten(deinit self):
        print("eaten", self.id)

struct W(Movable):
    var a: C
    var b: C

    def __init__(out self, var a: C, var b: C):
        self.a = a^
        self.b = b^

    def __deinit__(deinit self):
        print("wdrop", self.a.id, self.b.id)

    def consume(deinit self):
        print("consume", self.a.id, self.b.id)


def main():
    var w = W(C(1), C(2))
    var n = 3
    if n > 5:
        w.a = C(7)
    w^.consume()
    print("end")
