@fieldwise_init
struct T(ImplicitlyCopyable):
    var n: Int

    def first(self, x: T) -> Int:
        return self.n


def pick(ref a: T, ref b: T, f: Bool) -> ref[a, b] T:
    if f:
        return a
    return b


def main():
    var a = T(1)
    var b = T(5)
    ref r = pick(a, b, True)
    print(r.first(b))
