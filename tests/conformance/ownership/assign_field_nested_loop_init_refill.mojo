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
        self.b = C(1)
        var i = 0
        self.a = C(5)
        while i < n:
            self.a = C(500 + i)
            var j = 0
            while j < 2:
                print("see", self.a.id)
                self.a = C(510 + i * 2 + j)
                j += 1
            i += 1


def main():
    var w = W(2)
    print("end", w.a.id, w.b.id)
