# A field and a nested field of a call that returns a reference (#83).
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
    print(same(p).a, same(p).i.b)
    print((same(p)).a)
    print(p.me().me().i.b)
    if same(p).a == 0:
        print("zero")
    elif same(p).i.b == 2:
        print("two")
