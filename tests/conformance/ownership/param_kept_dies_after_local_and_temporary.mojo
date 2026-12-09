struct C(ImplicitlyCopyable):
    var id: Int

    def __init__(out self, id: Int):
        self.id = id

    def __deinit__(deinit self):
        print("cdel", self.id)


def cval(ref a: C, ref b: C, c: C) -> ref [a] C:
    return a


def f(var p: C):
    var l = C(7)
    var y = cval(p, l, C(5))
    print("after", y.id)


def main():
    f(C(6))
