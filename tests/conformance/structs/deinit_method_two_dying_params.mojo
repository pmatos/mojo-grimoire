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

    def merge(deinit self, deinit o: Self):
        print("merge", self.a.id, o.b.id)
        print("tail")


def main():
    var w = W(C(1), C(2))
    var u = W(C(3), C(4))
    w^.merge(u^)
    print("end")
