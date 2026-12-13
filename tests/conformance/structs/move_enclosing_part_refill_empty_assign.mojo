@fieldwise_init
struct Tok(Movable):
    var n: Int

    def __deinit__(deinit self):
        print("drop", self.n)


@fieldwise_init
struct Duo(Movable):
    var a: Tok
    var b: Tok


@fieldwise_init
struct Quad(Movable):
    var a: Duo
    var b: Duo


@fieldwise_init
struct Box(Movable):
    var q: Quad


def main():
    var x = Box(Quad(Duo(Tok(1), Tok(2)), Duo(Tok(3), Tok(4))))
    var orig = x.q^
    print(orig.a.a.n)
    x.q.a.a = Tok(5)
    var k = x.q.a.a^
    x.q.a = Duo(Tok(8), Tok(9))
    print(k.n, x.q.a.a.n)
    var j = x.q.a^
    x.q = Quad(Duo(Tok(6), Tok(7)), Duo(Tok(8), Tok(9)))
    print(j.a.n, x.q.b.a.n)
