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


def after_print(mut r: Res):
    print("use", r.id)
    print("mid")
    r = make(side(2))
    print("after_print end")


def never_read(mut r: Res):
    print("start")
    r = make(side(3))
    print("never_read end")


def then_returned(mut r: Res) -> Int:
    print("use", r.id)
    r = make(side(4))
    return r.id


def with_len(mut xs: List[Res]):
    print("len", len(xs))
    print("mid")
    xs = [make(side(5))]
    print("with_len end")


def main():
    var r = Res(1, True)
    after_print(r)
    print("main", r.id)
    never_read(r)
    print("main", r.id)
    var k = then_returned(r)
    print("main", r.id, k)
    var xs: List[Res] = [make(6)]
    with_len(xs)
    print("main", xs[0].id)
    print("end")
