struct T(ImplicitlyCopyable):
    var n: Int

    def __init__(out self, n: Int):
        print("init", n)
        self.n = n

    def __deinit__(deinit self):
        print("del", self.n)

    def __add__(self, o: T) -> T:
        print("add", self.n, o.n)
        return T(self.n + o.n)


def first(a: T, b: T) -> T:
    print("first", a.n, b.n)
    return a


def first3(a: T, b: T, c: T) -> T:
    print("first3", a.n, b.n, c.n)
    return a


def mk(k: Int) -> T:
    print("mk", k)
    return T(k)


struct Res(Movable):
    var id: Int

    def __init__(out self, id: Int):
        print("init R", id)
        self.id = id

    def __deinit__(deinit self):
        print("drop R", self.id)

    def __add__(self, o: Res) -> Res:
        print("add R", self.id, o.id)
        return Res(self.id + o.id)


def merge(a: Res, b: Res) -> Res:
    print("merge", a.id, b.id)
    return Res(a.id + b.id)


def view(ref r: Res) -> ref [r] Res:
    print("view", r.id)
    return r


def target_declared_first():
    var s = Res(1)
    var t = Res(2)
    ref r = s
    r = merge(t, r)
    print("s", s.id)


def target_declared_last():
    var t = Res(2)
    var s = Res(1)
    ref r = s
    r = merge(r, t)
    print("s", s.id)


def through_other_ref():
    var s = Res(1)
    var t = Res(2)
    ref r = s
    ref q = s
    r = merge(t, q)
    print("s", s.id)


def operator():
    var s = Res(1)
    var t = Res(2)
    ref r = s
    r = r + t
    print("s", s.id)


def returned_ref_arg():
    var s = Res(1)
    var t = Res(2)
    ref r = s
    r = merge(view(s), t)
    print("s", s.id)


def with_temporary():
    var s = T(1)
    var t = T(2)
    ref r = s
    r = first3(r, mk(7), t)
    print("s", s.n)


def target_unused():
    var t = T(5)
    var s = T(1)
    ref r = s
    r = r + t
    print("unused")


def main():
    target_declared_first()
    print("--")
    target_declared_last()
    print("--")
    through_other_ref()
    print("--")
    operator()
    print("--")
    returned_ref_arg()
    print("--")
    with_temporary()
    print("--")
    target_unused()
