@fieldwise_init
struct C(ImplicitlyCopyable):
    var n: Int

    def __deinit__(deinit self):
        print("del", self.n)


struct W(Movable):
    var a: C
    var x: List[C]

    def __init__(out self):
        self.a = C(1)
        self.x = [C(20), C(21)]

    def __deinit__(deinit self):
        self.x[0] = C(self.a.n)
        print("stored")


def main():
    var w = W()
    _ = w^
