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


def big(var c: C) -> Bool:
    print("cond", c.id)
    return c.id < 3


def main():
    var w = W(C(1), C(2))
    var i = 0
    while i < 2:
        var j = 0
        while big(w.a^):
            w.a = C(j + 1)
            j += 1
        w.a = C(200 + i)
        i += 1
    print("end", w.a.id)
