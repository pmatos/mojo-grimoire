struct S(Movable):
    var v: Int

    def __init__(out self, v: Int):
        self.v = v

    def __deinit__(deinit self):
        print("del", self.v)


def f(var a: S) -> ref [a] S:
    print("in")
    return a


def main():
    var s = S(1)
    f(s^)
    print("end")
