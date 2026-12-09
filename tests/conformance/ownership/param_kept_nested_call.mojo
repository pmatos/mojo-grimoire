struct C(ImplicitlyCopyable):
    var id: Int

    def __init__(out self, id: Int):
        self.id = id

    def __deinit__(deinit self):
        print("cdel", self.id)


def cfirst(ref a: C, ref b: C) -> ref [a] C:
    return a


def cw(ref a: C, ref b: C) -> ref [a] C:
    return cfirst(a, b)


def f(var p: C):
    var l = C(7)
    var y = cw(p, l)
    print("after", y.id)


def main():
    f(C(1))
