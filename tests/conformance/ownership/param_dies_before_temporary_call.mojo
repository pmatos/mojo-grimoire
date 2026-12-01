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


def g3(a: Res, b: Res, c: Res) -> Bool:
    print("g3", a.id, b.id, c.id)
    return True


def gr(ref a: Res, ref b: Res) -> Bool:
    print("gr", a.id, b.id)
    return True


def mk(n: Int) -> Res:
    return Res(n)


def with_local(var p: Res):
    var l = Res(2)
    print(g3(l, p, mk(5)))
    print("after with_local")


def by_ref(var p: Res):
    print(gr(p, Res(6)))
    print("after by_ref")


def two(var p: Res, var q: Res):
    print(g3(p, Res(7), q))
    print("after two")


def main():
    with_local(Res(1))
    by_ref(Res(3))
    two(Res(10), Res(11))
    print("end")
