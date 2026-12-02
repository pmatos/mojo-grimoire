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


struct Box(Movable):
    var base: Int

    def __init__(out self, base: Int):
        self.base = base

    def __getitem__(self, k: Int) -> Res:
        print("get", k)
        return Res(self.base + k)

    def __setitem__(mut self, k: Int, var v: Res):
        pass


def same(ref x: Res) -> ref [x] Res:
    return x


def pick(ref a: Res, ref b: Res) -> ref [a, b] Res:
    return a


def g3(a: Res, b: Res, c: Res) -> Int:
    print("g3", a.id, b.id, c.id)
    return a.id + b.id + c.id


def g4(a: Res, b: Res, c: Res, d: Res) -> Int:
    print("g4", a.id, b.id, c.id, d.id)
    return a.id + b.id + c.id + d.id


def at_return() -> Int:
    return g3(Res(30), same(Res(31)), Res(32))


def with_param(var p: Res):
    var l = Res(41)
    print(g4(same(Res(42)), l, p, Res(43)))
    print("after with_param")


def main():
    print(g3(Res(1), same(Res(2)), Res(3)))
    print(g3(Res(4), Res(5), same(Res(6))))
    print(g4(Res(7), pick(Res(8), Res(9)), Res(10), Res(11)))
    var b = Box(0)
    print(g4(same(Res(12)), b[13], Res(14), same(Res(15))))
    var x = g3(Res(16), same(Res(17)), Res(18))
    x = g3(Res(19), same(Res(20)), Res(21))
    print(x)
    if g3(Res(22), same(same(Res(23))), Res(24)) > 0:
        print("yes")
    var l = Res(25)
    var y = g4(Res(26), same(Res(27)), l, Res(28))
    print(y)
    ref r = same(Res(29))
    print(g3(Res(33), r, Res(34)))
    print(at_return())
    with_param(Res(40))
    print("end")
