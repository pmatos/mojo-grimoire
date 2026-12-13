@fieldwise_init
struct S(Movable):
    var v: Int

    def __deinit__(deinit self):
        print("del", self.v)


def f(var a: S, c: Bool) -> ref [a] S:
    if c:
        return a^
    print("after")
    return a^


def main():
    var s = S(1)
    ref r = f(s^, False)
    print("end")
