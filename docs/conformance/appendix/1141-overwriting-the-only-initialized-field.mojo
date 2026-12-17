@fieldwise_init
struct Tok(Movable):
    var n: Int

    def __deinit__(deinit self):
        print("drop", self.n)


@fieldwise_init
struct Duo(Movable):
    var a: Tok
    var b: Tok


def main():
    var q: Duo
    q.a = Tok(5)
    q.a = Tok(6)
    var k = q.a^
    q = Duo(Tok(8), Tok(9))
    print(k.n, q.a.n)
