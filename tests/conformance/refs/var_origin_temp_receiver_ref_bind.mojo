@fieldwise_init
struct S(ImplicitlyCopyable, Movable):
    var x: Int

    def m(var self) -> ref [self] S:
        print("body", self.x)
        return self

    def __deinit__(deinit self):
        print("drop", self.x)


def same(ref a: S) -> ref[a] S:
    return a


def main():
    ref r = same(S(1))
    ref q = r.m()
    print("after")
