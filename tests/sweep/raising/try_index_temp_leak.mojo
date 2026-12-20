@fieldwise_init
struct C(Movable):
    var n: Int

    def __deinit__(deinit self):
        print("del", self.n)


struct E(Movable):
    var l: List[Int]

    def __init__(out self):
        self.l = [1]

    def __getitem__(self, i: Int) raises -> Int:
        raise Error("e")

    def __setitem__(mut self, i: Int, v: Int):
        self.l[0] = v


struct A(Movable):
    var l: List[Int]

    def __init__(out self):
        self.l = [1]

    def __getitem__(self, c: C) -> Int:
        return c.n

    def __setitem__(mut self, c: C, v: Int):
        self.l[0] = v


def two(a: Int, b: Int):
    print(a, b)


def main():
    var e = E()
    var a = A()
    try:
        two(e[0], a[C(3)])
    except err:
        print("caught", err)
    print("after")
