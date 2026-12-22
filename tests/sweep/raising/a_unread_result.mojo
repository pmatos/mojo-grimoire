@fieldwise_init
struct W(Movable):
    var n: Int
    var k: Int

    def __deinit__(deinit self):
        print("del", self.n, self.k)


@fieldwise_init
struct P(Movable):
    var w: W
    var b: Int


def mk(n: Int) raises -> W:
    if n > 1:
        raise Error("e")
    return W(n, 5)


def declared(n: Int) raises:
    var v = mk(n)
    print("declared")


def replaced(n: Int) raises:
    var v = W(7, 0)
    print(v.n)
    v = mk(n)
    print("replaced")


def part(n: Int) raises:
    var p = P(W(8, 0), 6)
    print(p.b)
    p.w = mk(n)
    print("part")


def main():
    for i in range(1, 3):
        try:
            declared(i)
        except e:
            print(e)
        try:
            replaced(i)
        except e:
            print(e)
        try:
            part(i)
        except e:
            print(e)
