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
    var i = 0
    while i < 2:
        var j = 0
        while j < 1:
            var t = take(w.a^)
            print("t", t.id)
            j += 1
        w.a = C(300 + i)
        i += 1
    print("end", w.a.id)
