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


def check(r: Res) -> Bool:
    print("check", r.id)
    return True


def rebuild(k: Int, go: Bool) -> Res:
    print("rebuild", k, go)
    return Res(k, go)


def consume(var r: Res) -> Res:
    print("consume", r.id)
    return Res(r.id + 1, True)


def main():
    var s = Res(1, True)
    var t = Res(2, True)
    ref r = s
    r = Res(peek(r) + 2, False)
    print("s", s.id)
    r = rebuild(side(4), flag(0) or check(r))
    print("s", s.id)
    r = rebuild(peek(r), flag(side(5)))
    print("s", s.id)
    r = rebuild(two(r, make(6)), True)
    print("s", s.id)
    r = rebuild(t.id, True)
    print("s", s.id)
    r = rebuild(r.id + 1, True)
    print("s", s.id)
    r = consume(t^)
    print("s", s.id)
    print("mid")
    r = make(side(7))
    print("end", s.id)
