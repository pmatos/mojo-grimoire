@fieldwise_init
struct T(ImplicitlyCopyable):
    var n: Int


def pick(ref a: T, ref b: T, f: Bool) -> ref[a, b] T:
    if f:
        return a
    return b


def first(a: T, b: T) -> T:
    return a


def f(ref a: T):
    var b = T(5)
    var z = first(pick(a, b, True), b)
    print(z.n)


def main():
    var a = T(1)
    f(a)
