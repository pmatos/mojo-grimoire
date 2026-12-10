struct C(ImplicitlyCopyable):
    var id: Int

    def __init__(out self, id: Int):
        self.id = id

    def __deinit__(deinit self):
        print("drop", self.id)


def show(c: C):
    print("show", c.id)


struct W(Movable):
    var a: C
    var b: C

    def __init__(out self, var a: C, var b: C):
        self.a = a^
        self.b = b^

    def __deinit__(deinit self):
        var i = 0
        while i < 2:
            print("loop", i)
            show(self.a)
            i += 1
        print("after", self.b.id)


def main():
    var w = W(C(1), C(2))
    print("end")
