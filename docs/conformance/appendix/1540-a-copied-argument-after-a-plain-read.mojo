@fieldwise_init
struct C(ImplicitlyCopyable):
    var n: Int

    def __deinit__(deinit self):
        print("del", self.n)


def iv(a: Int, var c: C):
    print("iv", a, c.n)

def main():
    var g = C(1)
    var c = C(11)       # C is ImplicitlyCopyable
    iv(g.n, c)
