@fieldwise_init
struct P(ImplicitlyCopyable):
    var v: Int

    def me(ref self) -> ref[self] P:
        return self

    def __deinit__(deinit self):
        print("drop", self.v)


def same(ref a: P) -> ref[a] P:
    return a


def pick(ref a: P, b: P) -> ref[a] P:
    return a


struct Holder:
    var a: P

    def __init__(out self, var a: P):
        self.a = a^

    def __deinit__(deinit self):
        var y = same(self.a)
        print("in deinit", y.v)


def declared(var a: P):
    var y = same(a)
    print("declared", y.v)


def assigned(var a: P):
    var y = P(9)
    print(y.v)
    y = same(a)
    print("assigned", y.v)


def method(var a: P):
    var y = a.me()
    print("method", y.v)


def reassigned(var a: P):
    a = same(a)
    print("reassigned", a.v)


def with_temporary(var a: P):
    var y = pick(a, P(5))
    print("with_temporary", y.v)


def main():
    declared(P(1))
    assigned(P(2))
    method(P(3))
    reassigned(P(4))
    with_temporary(P(6))
    var h = Holder(P(7))
    print(h.a.v)
    print("end")
