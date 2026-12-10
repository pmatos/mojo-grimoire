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


def main():
    var w = W(C(1), C(2))
    var i = 0
    while i < 2:
        w.b = C(100 + i)
        var j = 0
        while j < 2:
            var k = 0
            while k < 2:
                w.a = C(10 + i * 4 + j * 2 + k)
                k += 1
            print("mid", w.a.id, w.b.id)
            j += 1
        i += 1
    print("end")
