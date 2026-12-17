@fieldwise_init
struct C(ImplicitlyCopyable):
    var id: Int

    def __deinit__(deinit self):
        print("drop", self.id)


@fieldwise_init
struct X(Movable):
    var a: C
    var b: C

    def __deinit__(deinit self):
        print("xdrop")

    def m2(deinit self):    # fields a: C, then b: C
        print("m2")
        self = X(C(5), C(6))
        print("tail")


def main():
    var x = X(C(1), C(2))
    x^.m2()
