struct Res(Movable):
    var id: Int

    def __init__(out self, id: Int):
        self.id = id

    def __add__(self, other: Res) -> Res:
        print("add", self.id, other.id)
        return Res(self.id + other.id)

    def __deinit__(deinit self):
        print("drop", self.id)


def join(a: Res, b: Res) -> Res:
    print("join", a.id, b.id)
    return Res(a.id + b.id)


def by_call(var p: Res):
    var x = Res(7)
    x = join(x, p)
    print("after by_call", x.id)


def by_operator(var p: Res):
    var x = Res(8)
    x = x + p
    print("after by_operator", x.id)


def local_control():
    var p = Res(3)
    var x = Res(9)
    x = join(x, p)
    print("after local_control", x.id)


def main():
    by_call(Res(1))
    by_operator(Res(2))
    local_control()
    print("end")
