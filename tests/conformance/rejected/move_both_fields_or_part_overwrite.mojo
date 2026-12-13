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


def main():
    var q = Quad(Duo(Tok(1), Tok(2)), Duo(Tok(3), Tok(4)))
    if q.b.a.n == 3:
        var c = q.a^
        q.a.a = Tok(5)
        var k = q.a.a^
        print(c.a.n, k.n)
    else:
        var x = q.a.a^
        var y = q.a.b^
        print(x.n, y.n)
    q.a = Duo(Tok(8), Tok(9))
    print(q.a.a.n)
