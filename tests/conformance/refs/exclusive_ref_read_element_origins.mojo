@fieldwise_init
struct T(ImplicitlyCopyable):
    var n: Int


def pick(ref a: T, ref b: T, f: Bool) -> ref[a, b] T:
    if f:
        return a
    return b


def first(a: T, b: List[T]) -> T:
    return a


def main():
    var a: List[T] = [T(1)]
    var b = T(5)
    var z = first(pick(a[0], b, True), a)
    print(z.n)
