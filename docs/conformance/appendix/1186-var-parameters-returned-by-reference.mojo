@fieldwise_init
struct S(Movable):
    var id: Int

    def __deinit__(deinit self):
        print("del", self.id)


def f(var a: S) -> ref [a] S:   # S is Movable, and prints as it is destroyed
    print("in")
    return a


def main():
    var s = S(1)
    ref r = f(s^)
    print("end")
