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


def decl(var p: Res):
    var r = p + Res(5)
    print("after decl", r.id)


def cond(var p: Res):
    if p < Res(6):
        print("yes")
    print("after cond")


def ret(var p: Res) -> Bool:
    return p < Res(7)


def stmt(var p: Res):
    p.show(Res(8))
    print("after stmt")


def assign(var p: Res):
    p = p + Res(9)
    print("after assign", p.id)


def main():
    decl(Res(1))
    cond(Res(2))
    print(ret(Res(3)))
    stmt(Res(4))
    assign(Res(5))
    print("end")
