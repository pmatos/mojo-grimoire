@fieldwise_init
struct S(ImplicitlyCopyable, Movable):
    var x: Int

    def m(var self) -> ref [self] S:
        print("body", self.x)
        return self

    def __deinit__(deinit self):
        print("drop", self.x)


def main():
    var x = S(1)
    ref r = x.m()
    print("after", x.x)
