# Methods called on, and fields replaced in, the result of a call (#83).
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
    same(p).bump()
    same(p).l.append(3)
    same(p).i = I(8)
    p.me().a = 9
    print(p.a, p.i.b, len(p.l))
    print(same(p).a.copy())
