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
    while i < 3:
        if i == 1:
            var j = 0
            while j < 2:
                print("in", w.a.id, j)
                j += 1
        else:
            w.a = C(400 + i)
        i += 1
    print("end", w.a.id)
