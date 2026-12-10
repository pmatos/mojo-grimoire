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

    def swap(mut self, var x: Res):
        print("go", self.r.go)
        print("mid")
        self.r = x^
        print("after", self.r.id)


def peek(h: Holder) -> Int:
    print("peek", h.r.id)
    return h.r.id


def owned_param(var h: Holder):
    print("go", h.r.go)
    print("mid")
    h.r = Res(50, False)
    print("after", h.r.id)


def mut_param(mut h: Holder):
    print("go", h.r.go)
    print("mid")
    h.r = Res(60, False)
    print("after", h.r.id)


def moved_out():
    var h = Holder(Res(7, True), 5)
    print("go", h.r.go)
    var old = h.r^
    print("mid")
    h.r = Res(70, False)
    print("after", h.r.id, old.id)


def transferred():
    var h = Holder(Res(8, True), 5)
    var g = Holder(Res(80, False), 7)
    print("go", h.r.go)
    print("mid")
    h.r = g.r^
    g.r = Res(81, True)
    print("after", h.r.id)


def rhs_read():
    var h = Holder(Res(9, True), 5)
    print("go", h.r.go)
    h.r = Res(peek(h) + 100, False)
    print("unused")


def main():
    var h = Holder(Res(1, True), 5)
    h.swap(Res(11, False))
    print("--")
    owned_param(Holder(Res(2, True), 5))
    print("--")
    mut_param(h)
    print("--")
    moved_out()
    print("--")
    transferred()
    print("--")
    rhs_read()
