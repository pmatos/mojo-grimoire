def never_taken() -> Bool:
    return False


struct Res(Movable):
    var id: Int
    var go: Bool

    def __init__(out self, id: Int, go: Bool):
        self.id = id
        self.go = go

    def __deinit__(deinit self):
        print("drop", self.id)


struct Holder(Movable):
    var r: Res
    var k: Int

    def __init__(out self, var r: Res, k: Int):
        self.r = r^
        self.k = k


@fieldwise_init
struct Pair(Movable):
    var r: Res
    var k: Int


@fieldwise_init
struct Wrap(Movable):
    var p: Pair
    var n: Int


def straight():
    var h = Holder(Res(1, True), 5)
    print("go", h.r.go)
    print("mid")
    h.r = Res(10, False)
    print("after", h.r.id)


def in_branch():
    var h = Holder(Res(2, True), 5)
    print("go", h.r.go)
    if h.k > 0:
        print("mid")
        h.r = Res(20, False)
    print("after", h.r.id)


def in_loop():
    var h = Holder(Res(3, True), 5)
    var i = 0
    while i < 2:
        if never_taken(): continue
        print("go", h.r.go)
        print("mid")
        h.r = Res(30 + i, False)
        print("after", h.r.id)
        i += 1


def nested():
    var w = Wrap(Pair(Res(4, True), 6), 9)
    print("go", w.p.r.go)
    print("mid")
    w.p.r = Res(40, False)
    print("after", w.p.r.id)


def main():
    straight()
    print("--")
    in_branch()
    print("--")
    in_loop()
    print("--")
    nested()
