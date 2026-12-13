@fieldwise_init
struct T(ImplicitlyCopyable):
    var n: Int


def pickc(ref a: T, ref b: T, ref c: T, f: Bool) -> ref[a, b, c] T:
    if f:
        return a
    return b


def first3(a: T, b: T, c: T) -> T:
    return a


def main():
    var a = T(1)
    var b = T(5)
    var c = T(6)
    var d = T(7)
    a = first3(pickc(a, b, c, False), d, b)
    print(a.n)
