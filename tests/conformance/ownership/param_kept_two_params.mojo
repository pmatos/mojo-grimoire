struct C(ImplicitlyCopyable):
    var id: Int

    def __init__(out self, id: Int):
        self.id = id

    def __deinit__(deinit self):
        print("cdel", self.id)


def cpick(ref a: C, ref b: C) -> ref [a, b] C:
    return a


def f(var p: C, var q: C):
    var y = cpick(p, q)
    print("after", y.id)


def main():
    f(C(1), C(2))
