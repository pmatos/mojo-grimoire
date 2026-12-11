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
            self^.other()
        else:
            print("no", self.b.id)
        print("tail")


def main():
    var w = W(C(1), C(2))
    w^.get(False)
    print("end")
