struct C(ImplicitlyCopyable):
    var id: Int

    def __init__(out self, id: Int):
        self.id = id

    def __deinit__(deinit self):
        print("drop", self.id)


struct W(Copyable):
    var a: C
    var b: C

    def __init__(out self, var a: C, var b: C):
        self.a = a^
        self.b = b^


def take(var c: C) -> C:
    print("took", c.id)
    return C(c.id + 1)


def main():
    var w = W(C(1), C(2))
    var t = take(w.a^)
    var i = 0
    while i < 2:
        var j = 0
        while j < 2:
            var k = 0
            while k < 1:
                w.a = C(620 + j)
                k += 1
            j += 1
        i += 1
    w.a = C(699)
    print("after", w.a.id, t.id)
