struct P(ImplicitlyCopyable):
    var v: Int

    def __init__(out self, v: Int):
        self.v = v
        print("mk", v)

    def __deinit__(deinit self):
        print("drop", self.v)


def same(ref x: P) -> ref [x] P:
    return x


def mk(v: Int) -> P:
    return P(v)


def main():
    var a = mk(1)
    same(a)
    print("x")
    same(mk(2))
    print("y")
