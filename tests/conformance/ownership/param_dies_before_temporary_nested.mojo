struct Res(Movable):
    var id: Int

    def __init__(out self, id: Int):
        self.id = id

    def __lt__(self, other: Res) -> Bool:
        print("lt", self.id, other.id)
        return self.id < other.id

    def __add__(self, other: Res) -> Res:
        print("add", self.id, other.id)
        return Res(self.id + other.id)

    def show(self, other: Res) -> Bool:
        print("show", self.id, other.id)
        return True

    def __deinit__(deinit self):
        print("drop", self.id)


def h(b: Bool, s: Res) -> Bool:
    print("h", s.id)
    return b


def inner(var p: Res):
    print(h(p < Res(5), Res(6)))
    print("after inner")


def local_inner(var p: Res):
    var l = Res(2)
    print(h(l < Res(7), Res(8)))
    print("after local_inner", p.id)


def logic(var p: Res, t: Bool):
    print(t or p < Res(9))
    print("after logic")


def main():
    inner(Res(1))
    local_inner(Res(3))
    logic(Res(4), False)
    logic(Res(10), True)
    print("end")
