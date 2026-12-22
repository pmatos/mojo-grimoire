@fieldwise_init
struct W(Movable):
    var n: Int

    def __deinit__(deinit self):
        print("del", self.n)


def yes() -> Bool:
    var v = W(1)
    print("yes")
    return 1 < 2 or v.n == 0


def no() -> Bool:
    var v = W(2)
    print("no")
    return False and v.n == 0


def test():
    var v = W(3)
    print("test")
    if True or v.n == 0:
        print("then")


def right() -> Bool:
    var v = W(4)
    print("right")
    return v.n == 0 or True


def main():
    print(yes())
    print(no())
    test()
    print(right())
