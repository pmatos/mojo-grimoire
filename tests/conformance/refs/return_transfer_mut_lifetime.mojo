@fieldwise_init
struct S(Movable):
    var v: Int

    def __deinit__(deinit self):
        print("del", self.v)


def f(mut a: S) -> ref [a] S:
    print("in")
    return a^


def main():
    var s = S(1)
    ref r = f(s)
    print("got", r.v)
    print("s", s.v)
    print("end")
