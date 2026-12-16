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


def setit(mut p: P) -> Int:
    p.a = 100
    return 7


def arg(x: Int) -> Int:
    print("arg", x)
    return x


def main():
    var p = P(1, I(2), [4, 5])
    print(arg(2), same(p).a)
    print(~p.a, same(p).i.b)
    print(p.l[0], same(p).l[1])
    print(arg(3), same(p).me().a)
