# A `ref` binding of a field or an element of a call writes into the origin (#83).
@fieldwise_init
struct I(Copyable, Movable):
    var b: Int


@fieldwise_init
struct P(Movable):
    var a: Int
    var i: I
    var l: List[Int]

    def me(ref self) -> ref[self] Self:
        return self

    def bump(mut self):
        self.a += 1


def same(ref p: P) -> ref[p] P:
    print("same")
    return p


def main():
    var p = P(1, I(2), [4, 5])
    ref r = same(p).a
    r = 4
    ref e = same(p).l[1]
    e = 41
    _ = same(p).l
    print(p.a, p.l[1])
