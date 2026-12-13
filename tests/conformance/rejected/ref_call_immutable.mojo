# A field of a reference to a `read` argument may not be assigned (#83).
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


def ro(p: P) -> ref[p] P:
    return p


def main():
    var p = P(1, I(2), [4, 5])
    ro(p).a = 3
    print(p.a)
