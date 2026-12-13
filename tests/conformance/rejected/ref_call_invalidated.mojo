# An element of a list is invalidated by a later `mut` argument (#83).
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


def grow(mut p: P) -> Int:
    p.l.append(1)
    return 0


def main():
    var p = P(1, I(2), [4, 5])
    print(same(p).l[0], grow(p))
