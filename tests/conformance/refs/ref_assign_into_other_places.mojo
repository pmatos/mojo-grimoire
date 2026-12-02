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


@fieldwise_init
struct Holder(Movable):
    var r: Res
    var k: Int


def pick(ref a: Res, ref b: Res, first: Bool) -> ref [a, b] Res:
    if first:
        return a
    return b


def through_mut(mut b: Res):
    ref r = b
    print("use", r.id)
    print("mid")
    r = make(side(4))
    print("through_mut end")


def main():
    var h = Holder(Res(1, True), 5)
    ref f = h.r
    print("use", f.id)
    print("mid")
    f = make(side(2))
    print("field", h.r.id)
    var a = Res(6, True)
    var b = Res(7, True)
    ref p = pick(a, b, False)
    print("mid")
    p = make(side(8))
    print("picked", a.id, b.id)
    var xs = [make(9), make(10)]
    ref e = xs[0]
    print("mid")
    e = make(side(11))
    print("element", xs[0].id)
    var m = Res(12, True)
    through_mut(m)
    print("main", m.id)
    print("end")
