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


def var_then_mut(var a: Res, mut b: Res):
    print("use", a.id, b.id)
    b = Res(3, False)
    print("var_then_mut end")


def mut_then_var(mut b: Res, var a: Res):
    print("use", a.id, b.id)
    b = Res(4, False)
    print("mut_then_var end")


def two_muts(mut a: Res, mut b: Res):
    print("use", a.id, b.id)
    a = Res(5, False)
    b = Res(6, False)
    print("two_muts end")


def with_local(mut b: Res):
    var l = Res(7, True)
    print("use", l.id, b.id)
    b = Res(8, False)
    print("with_local end")


def with_temporary(mut b: Res):
    var x = two(b, make(9))
    b = Res(10, False)
    print("with_temporary end", x)


def main():
    var a = Res(1, True)
    var b = Res(2, True)
    var_then_mut(Res(11, True), b)
    mut_then_var(b, Res(12, True))
    two_muts(a, b)
    with_local(b)
    with_temporary(b)
    print("main", a.id, b.id)
    print("end")
