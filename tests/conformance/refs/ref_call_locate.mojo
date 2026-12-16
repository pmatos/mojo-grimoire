@fieldwise_init
struct S(ImplicitlyCopyable, Movable):
    var x: Int

    def m(var self) -> ref [self] S:
        print("body", self.x)
        return self

    def __deinit__(deinit self):
        print("drop", self.x)


def pass_on(var a: S) -> ref[a] S:
    print("body", a.x)
    return a


def main():
    var x = S(1)
    ref r = pass_on(x).x
    var y = S(2)
    ref q = y.m().x
    print("ok")
