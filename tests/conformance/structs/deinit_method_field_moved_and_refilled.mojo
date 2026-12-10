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

    def __init__(out self, var a: C, var b: C):
        self.a = a^
        self.b = b^

    def __deinit__(deinit self):
        print("wdrop", self.a.id, self.b.id)

    def consume(deinit self):
        sink(self.a^)
        self.a = C(8)
        print("consume", self.a.id, self.b.id)
        print("tail")


def main():
    var w = W(C(1), C(2))
    w^.consume()
    print("end")
