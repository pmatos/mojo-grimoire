@fieldwise_init
struct S(Movable):
    var v: Int

    def __deinit__(deinit self):
        print("del", self.v)


def f(var a: S) -> ref [a] S:
    print("in")
    return a^


def main():
    var s = S(1)
    ref r = f(s^)
    print("got")
    s = S(2)
    print("got", r.v)
    print("end")
