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


struct Pair(Movable):
    var sum: Int

    def __init__(out self, a: Res, b: Res):
        print("pair", a.id, b.id)
        self.sum = a.id + b.id

    def __deinit__(deinit self):
        print("drop pair", self.sum)


struct Maker(Movable):
    var base: Int

    def __init__(out self, base: Int):
        self.base = base

    def twin(self, a: Res, b: Res) -> Res:
        print("twin", self.base, a.id, b.id)
        return Res(self.base + a.id + b.id)

    def __deinit__(deinit self):
        print("drop maker", self.base)


def same(ref x: Res) -> ref [x] Res:
    return x


def join(a: Res, b: Res) -> Res:
    print("join", a.id, b.id)
    return Res(a.id + b.id)


def with_param(var p: Res):
    join(Res(1), p)
    print("after with_param")


def main():
    join(Res(100), Res(200))
    Pair(Res(10), Res(20))
    var m = Maker(1000)
    m.twin(Res(30), Res(40))
    var l = Res(50)
    join(l, Res(60))
    join(same(Res(70)), Res(80))
    var b = Box(0)
    join(b[90], Res(91))
    with_param(Res(7))
    print("end")
