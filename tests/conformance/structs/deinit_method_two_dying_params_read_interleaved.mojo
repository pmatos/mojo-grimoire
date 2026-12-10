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

    def merge(deinit self, deinit o: Self):
        print("merge", o.b.id, self.a.id, o.a.id, self.b.id, o.c.id, self.c.id)
        print("tail")


def main():
    var w = W(C(1), C(2), C(3))
    var u = W(C(4), C(5), C(6))
    w^.merge(u^)
    print("end")
