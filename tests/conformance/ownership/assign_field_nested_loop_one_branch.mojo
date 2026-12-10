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
        var j = 0
        while j < 2:
            if i == j:
                w.a = C(20 + i + j)
            else:
                print("keep", w.a.id)
            j += 1
        i += 1
    print("end", w.a.id)
