@fieldwise_init
struct T(ImplicitlyCopyable):
    var n: Int


def pick(ref a: T, ref b: T, f: Bool) -> ref[a, b] T:
    if f:
        return a
    return b


def first(a: T, b: T) -> T:
    return a


def main():
    var a = T(1)
    var b = T(5)
    a = first(pick(a, b, True), b)
    print(a.n)
