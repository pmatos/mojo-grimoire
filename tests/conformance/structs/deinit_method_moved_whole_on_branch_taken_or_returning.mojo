struct C(ImplicitlyCopyable):
    var id: Int

    def __init__(out self, id: Int):
        self.id = id

    def __deinit__(deinit self):
        print("drop", self.id)


struct W(Movable):
    var a: C
    var b: C

    def __init__(out self, var a: C, var b: C):
        self.a = a^
        self.b = b^

    def __deinit__(deinit self):
        print("wdrop", self.a.id, self.b.id)

    def other(deinit self):
        print("other", self.a.id)

    def get(deinit self, c: Bool):
        if c:
            var t = self^
            print("moved", t.a.id)
        else:
            print("no", self.b.id)
        print("tail")

    def get2(deinit self, c: Bool):
        if c:
            self^.other()
            return
        print("no", self.b.id)
        print("tail")


def main():
    var w = W(C(1), C(2))
    w^.get(True)
    print("--")
    var w2 = W(C(1), C(2))
    w2^.get2(False)
    print("end")
