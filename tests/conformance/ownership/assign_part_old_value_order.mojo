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


struct H(Movable):
    var u: T
    var v: T

    def __init__(out self, var u: T, var v: T):
        self.u = u^
        self.v = v^


struct G(Movable):
    var u: T
    var v: T

    def __init__(out self, var u: T, var v: T):
        self.u = u^
        self.v = v^

    def __deinit__(deinit self):
        print("del G")


struct I(Movable):
    var u: T
    var v: T

    def __init__(out self, var u: T, var v: T):
        self.u = u^
        self.v = v^
        var b = T(5)
        self.u = first(self.u, b)
        print("init done")

    def upd(mut self, var c: T):
        var b = T(6)
        self.u = first3(self.u, b, c)
        print("upd done")


def mut_param(mut h: I, var c: T):
    var b = T(8)
    h.u = first3(h.u, c, b)
    print("mut_param done")


def field_of_self():
    var i = I(T(1), T(2))
    i.upd(T(3))
    mut_param(i, T(9))
    print("i", i.u.n)


def field_later_declared():
    var h = H(T(1), T(2))
    var b = T(5)
    h.u = first(h.u, b)
    print("h", h.u.n)


def field_earlier_declared():
    var b = T(5)
    var h = H(T(1), T(2))
    h.u = first(h.u, b)
    print("h", h.u.n)


def field_with_temporary():
    var h = H(T(1), T(2))
    var b = T(5)
    h.u = first3(h.u, mk(7), b)
    print("h", h.u.n)


def field_holder_unused():
    var h = H(T(1), T(2))
    var b = T(5)
    h.u = first(h.u, b)
    print("unused")


def field_of_deinit_struct():
    var g = G(T(1), T(2))
    var b = T(5)
    g.u = first(g.u, b)
    print("g", g.u.n)


def element_later_declared():
    var l = [T(1), T(2)]
    var b = T(5)
    l[0] = first(l[0], b)
    print("l", l[0].n)


def element_earlier_declared():
    var b = T(5)
    var l = [T(1), T(2)]
    l[1] = first3(l[1], mk(7), b)
    print("l", l[1].n)


def element_holder_unused():
    var b = T(5)
    var l = [T(1), T(2)]
    l[0] = l[0] + b
    print("unused")


def main():
    field_of_self()
    print("--")
    field_later_declared()
    print("--")
    field_earlier_declared()
    print("--")
    field_with_temporary()
    print("--")
    field_holder_unused()
    print("--")
    field_of_deinit_struct()
    print("--")
    element_later_declared()
    print("--")
    element_earlier_declared()
    print("--")
    element_holder_unused()
