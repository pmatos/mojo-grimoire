@fieldwise_init
struct P(Movable):
    var a: Int


def change(mut i: Int, ref p: P) -> ref[p] P:
    i += 1
    return p


@fieldwise_init
struct S(Movable):
    var n: Int

    def __getitem__(self, i: Int) -> Int:
        return self.n

    def __setitem__(mut self, i: Int, v: Int):
        print("set", i, v)


def main():
    var a = S(0)
    var p = P(1)
    var i = 0
    a[i] = change(i, p).a
    print(i)
