@fieldwise_init
struct I(ImplicitlyCopyable):
    var n: Int

    def get(self) -> Int:
        return self.n


@fieldwise_init
struct H(ImplicitlyCopyable):
    var t: I
    var u: I
    var n: Int


def mk(n: Int) -> I:
    print("mk", n)
    return I(n)


def mkh(n: Int) -> H:
    print("mkh", n)
    return H(I(n), I(n + 1), n)


def rd(t: I):
    print("rd", t.n)


def mu(mut t: I):
    print("mu", t.n)


def va(var t: I):
    print("va", t.n)


def rf(ref t: I):
    print("rf", t.n)


@fieldwise_init
struct P(ImplicitlyCopyable):
    var t: I


def ret() -> I:
    return mkh(1).t


def main():
    print("go")
    var y = ret()
    print("y", y.n)
