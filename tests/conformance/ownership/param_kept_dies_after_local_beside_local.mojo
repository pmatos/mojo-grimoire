struct C(ImplicitlyCopyable):
    var id: Int

    def __init__(out self, id: Int):
        self.id = id

    def __deinit__(deinit self):
        print("cdel", self.id)


def cthree(ref a: C, ref b: C, ref c: C) -> ref [a, b] C:
    return a


def f(var p: C):
    var l = C(7)
    var x = C(8)
    var y = cthree(p, x, l)
    print("after", y.id)


def main():
    f(C(9))
