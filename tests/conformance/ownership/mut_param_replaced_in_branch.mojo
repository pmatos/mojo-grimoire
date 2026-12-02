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


def one_branch(mut r: Res, c: Bool):
    if c:
        print("then")
        r = Res(2, False)
    else:
        print("else", r.id)
    print("one_branch end")


def test_then_both(mut r: Res):
    if r.go:
        print("then")
        r = make(side(3))
    else:
        print("else")
        r = make(side(4))
    print("test_then_both end")


def no_else(mut r: Res, c: Bool):
    print("start")
    if c:
        r = Res(5, False)
    print("no_else end")


def main():
    var r = Res(1, True)
    one_branch(r, True)
    print("main", r.id)
    one_branch(r, False)
    print("main", r.id)
    r = Res(6, True)
    test_then_both(r)
    print("main", r.id)
    no_else(r, True)
    print("main", r.id)
    no_else(r, False)
    print("main", r.id)
    print("end")
