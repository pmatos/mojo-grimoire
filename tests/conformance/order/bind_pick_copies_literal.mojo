struct W(ImplicitlyCopyable):
    var id: Int

    def __init__(out self, id: Int):
        self.id = id

    def __deinit__(deinit self):
        print("del", self.id)


def pick(a: W, b: W) -> ref [a, b] W:
    return a


def wwl(var a: W, var b: W, l: List[Int]):
    print("wwl", a.id, b.id, l[0])


struct S(Movable):
    var a: W
    var b: W
    var c: W

    def __init__(out self):
        self.a = W(1)
        self.b = W(2)
        self.c = W(3)

    def go(deinit self):
        ref r = pick(self.a, self.b)
        wwl(self.b, self.a, [self.c.id])
        print("e")


def main():
    var s = S()
    s^.go()
