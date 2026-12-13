@fieldwise_init
struct T(ImplicitlyCopyable):
    var n: Int


def first(a: T, b: T) -> T:
    return a


def same(ref arg: T) -> ref[arg] T:
    return arg


def main():
    var a = T(1)
    var z = first(same(a), a)
    print(z.n)
