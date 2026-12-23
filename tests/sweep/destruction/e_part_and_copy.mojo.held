@fieldwise_init
struct P(Copyable):
    var f: Int

    def __deinit__(deinit self):
        print("del", self.f)


@fieldwise_init
struct S(Copyable):
    var a: Int
    var p: P


def main():
    var u = S(10, P(4))
    u.p = P(5)
    var v = (u.a, u.copy())
    print("end")
