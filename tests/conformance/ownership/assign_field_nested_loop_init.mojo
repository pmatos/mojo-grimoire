struct C(ImplicitlyCopyable):
    var id: Int

    def __init__(out self, id: Int):
        self.id = id

    def __deinit__(deinit self):
        print("drop", self.id)


struct W(Movable):
    var a: C
    var b: C

    def __init__(out self, n: Int):
        self.a = C(0)
        self.b = C(1)
        var i = 0
        while i < n:
            var j = 0
            while j < 2:
                self.a = C(10 + i * 2 + j)
                j += 1
            i += 1


def main():
    var w = W(2)
    print("end", w.a.id, w.b.id)
