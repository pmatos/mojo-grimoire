struct P(ImplicitlyCopyable):
    var v: Int

    def __init__(out self, v: Int):
        self.v = v
        print("mk", v)

    def __deinit__(deinit self):
        print("drop", self.v)


def same(ref x: P) -> ref [x] P:
    return x


def main():
    var xs = List[P]()
    xs.append(P(10))
    same(xs[0])
    print("x")
    print(xs[0].v)
