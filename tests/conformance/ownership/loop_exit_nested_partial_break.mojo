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


def f(var w: W):
    var j = 0
    while j < 2:
        var i = 0
        while i < 3:
            var c = C(100 * j + i)
            if i == 1:
                w.a = c
                break
            i += 1
        print("outer", j, w.a.id)
        j += 1
        if j == 1:
            continue
    print("end")


def main():
    f(W(C(1), C(2)))
