struct T(Movable):
    var v: Int

    def __init__(out self, v: Int):
        self.v = v

    def __deinit__(deinit self):
        print("drop", self.v)


def same(ref x: T) -> ref [x] T:
    return x


def make(ref y: T) -> ref [y] T:
    return same(T(1))


def main():
    var t = T(5)
    ref r = same(t)
    print(r.v)
