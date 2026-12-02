struct Res(Movable):
    var id: Int
    var go: Bool

    def __init__(out self, id: Int, go: Bool):
        print("init", id)
        self.id = id
        self.go = go

    def __deinit__(deinit self):
        print("drop", self.id)


def peek(r: Res) -> Int:
    print("peek", r.id)
    return r.id


def side(k: Int) -> Int:
    print("side", k)
    return k


def make(k: Int) -> Res:
    print("make", k)
    return Res(k, True)


def two(a: Res, b: Res) -> Int:
    print("two", a.id, b.id)
    return a.id + b.id


def flag(k: Int) -> Bool:
    print("flag", k)
    return False


def rebuild(k: Int, go: Bool) -> Res:
    print("rebuild", k, go)
    return Res(k, go)


def by_peek(mut r: Res):
    r = Res(peek(r) + 1, False)


def before_later_operand(mut r: Res):
    r = rebuild(peek(r), flag(side(5)))


def with_temporary(mut r: Res):
    r = rebuild(two(r, make(5)), True)


def main():
    var r = Res(1, True)
    by_peek(r)
    print("main", r.id)
    before_later_operand(r)
    print("main", r.id)
    with_temporary(r)
    print("main", r.id)
    print("end")
