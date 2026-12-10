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
    print(xs[cid(p)])
    print("after")


def main():
    f(C(1), [10, 20, 30])
