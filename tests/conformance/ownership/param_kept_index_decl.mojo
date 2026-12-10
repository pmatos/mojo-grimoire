struct C(ImplicitlyCopyable):
    var id: Int

    def __init__(out self, id: Int):
        self.id = id

    def __deinit__(deinit self):
        print("cdel", self.id)


def cfirst(ref a: C, ref b: C) -> ref [a] C:
    return a


def cid(c: C) -> Int:
    print("cid", c.id)
    return c.id

def f(var p: C, xs: List[Int]):
    var l = C(7)
    var y = xs[cid(cfirst(p, l))]
    print("after", y)


def main():
    f(C(1), [10, 20, 30])
