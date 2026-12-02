struct Res(Movable):
    var id: Int

    def __init__(out self, id: Int):
        self.id = id

    def __lt__(self, other: Res) -> Bool:
        print("lt", self.id, other.id)
        return self.id < other.id

    def __add__(self, other: Res) -> Int:
        print("add", self.id, other.id)
        return self.id + other.id

    def show(self, a: Res, b: Res) -> Int:
        print("show", self.id, a.id, b.id)
        return self.id + a.id + b.id

    def __deinit__(deinit self):
        print("drop", self.id)


struct Pair(Movable):
    var sum: Int

    def __init__(out self, a: Res, b: Res):
        print("pair", a.id, b.id)
        self.sum = a.id + b.id

    def __deinit__(deinit self):
        print("drop pair", self.sum)


def mk(n: Int) -> Res:
    print("mk", n)
    return Res(n)


def join(a: Res, b: Res) -> Res:
    print("join", a.id, b.id)
    return Res(a.id + b.id)


def g2(a: Res, b: Res) -> Int:
    print("g2", a.id, b.id)
    return a.id + b.id


def g3(a: Res, b: Res, c: Res) -> Int:
    print("g3", a.id, b.id, c.id)
    return a.id + b.id + c.id


def take_mid(a: Res, var b: Res, c: Res) -> Int:
    print("take_mid", a.id, b.id, c.id)
    return a.id + b.id + c.id


def total() -> Int:
    return g3(Res(31), Res(32), Res(33))


def main():
    print(g2(mk(1), mk(2)))
    print(g3(Res(3), Res(4), Res(5)))
    print(Res(6) < Res(7))
    print(mk(8) + mk(9))
    print(g2(Res(10), join(Res(11), Res(12))))
    print(take_mid(Res(13), Res(14), Res(15)))
    var l = Res(16)
    print(l.show(Res(17), Res(18)))
    print(g3(Res(19), l, Res(20)))
    print(g2(Res(21), Res(22)), Res(23) < Res(24))
    var xs = [g2(Res(25), Res(26)), Res(27) + Res(28)]
    print(len(xs))
    if Res(29) < Res(30) and Res(1) < Res(2):
        print("both")
    var t = total()
    t = g3(Res(34), Res(35), Res(36))
    print(t)
    var p = Pair(Res(37), Res(38))
    print(p.sum)
    print("end")
