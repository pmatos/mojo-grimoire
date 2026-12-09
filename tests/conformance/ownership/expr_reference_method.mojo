struct P(ImplicitlyCopyable):
    var v: Int

    def __init__(out self, v: Int):
        self.v = v
        print("mk", v)

    def __deinit__(deinit self):
        print("drop", self.v)

    def same(ref self) -> ref [self] Self:
        return self


def mk(v: Int) -> P:
    return P(v)


def main():
    var a = mk(1)
    a.same()
    print("x")
    print(a.v)
