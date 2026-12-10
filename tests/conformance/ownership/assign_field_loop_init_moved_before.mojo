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
        self.a = C(0)
        var t = take(self.a^)
        var i = 0
        while i < n:
            self.a = C(700 + i)
            i += 1
        self.a = C(t.id + 790)
        print("built", t.id)


def take(var c: C) -> C:
    print("took", c.id)
    return C(c.id + 1)


def main():
    var w = W(2)
    print("end", w.a.id, w.b.id)
