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


def g3(a: Res, b: Res, c: Res) -> Int:
    print("g3", a.id, b.id, c.id)
    return a.id + b.id + c.id


def g4(a: Res, b: Res, c: Res, d: Res) -> Int:
    print("g4", a.id, b.id, c.id, d.id)
    return a.id + b.id + c.id + d.id


def main():
    var b = Box(0)
    print(g3(Res(1), b[2], Res(3)))
    print(g4(b[4], Res(5), b[6], Res(7)))
    print(b[8] < Res(9))
    print(Res(10) < b[11])
    var p = Pair(b[12], Res(13))
    print(p.sum)
    print("end")
