struct C(ImplicitlyCopyable):
    var id: Int

    def __init__(out self, id: Int):
        self.id = id

    def __deinit__(deinit self):
        print("drop", self.id)

    def eaten(deinit self):
        print("eaten", self.id)

    def bump(mut self):
        self.id += 100


def sink(var c: C):
    print("sink", c.id)

struct W(Movable):
    var a: C
    var b: C
    var c: C

    def __init__(out self, var a: C, var b: C, var c: C):
        self.a = a^
        self.b = b^
        self.c = c^

    def __deinit__(deinit self):
        print("wdrop")

    def combine(self, o: C) -> C:
        return C(self.a.id + o.id)

    def other(deinit self):
        print("other", self.a.id)

    def consume(deinit self):
        print("consume", self.b.id)
        self^.other()
        print("tail")


def main():
    var w = W(C(1), C(2), C(3))
    w^.consume()
    print("end")
