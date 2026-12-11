def never_taken() -> Bool:
    return False


@fieldwise_init
struct P(ImplicitlyCopyable):
    var v: Int

    def __add__(self, o: Self) -> Self:
        print("add", self.v, o.v)
        return P(self.v + o.v)

    def __bool__(self) -> Bool:
        print("bool", self.v)
        return self.v != 0

    def __deinit__(deinit self):
        print("drop", self.v)


def same(ref x: P) -> ref [x] P:
    return x


def pick(ref a: P, ref b: P, first: Bool) -> ref [a, b] P:
    if first:
        return a
    return b


def mk(v: Int) -> P:
    print("mk", v)
    return P(v)


def vv(ref x: P) -> Int:
    return x.v


def main():
    var i = 0
    while vv(same(mk(i))) < 2:
        if never_taken(): continue
        var q = same(mk(i)) + same(mk(10))
        print(q.v)
        i += 1
    if vv(same(mk(20))) == 20:
        print("then")
    print("end")
