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
    print(p.l[same(p).a])
    p.l[same(p).a] = arg(8)
    print(p.l)
    p.l[same(p).a] += arg(12)
    same(p).l[arg(0)] += arg(6)
    print(p.l)
