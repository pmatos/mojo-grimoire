struct W(ImplicitlyCopyable):
    var id: Int

    def __init__(out self, id: Int):
        self.id = id

    def __deinit__(deinit self):
        print("del", self.id)


struct V(Movable):
    var b: W

    def __init__(out self, id: Int):
        self.b = W(id)


def el(var w: W, l: List[Int]):
    print("el", w.id, l[0])


struct S(Movable):
    var a: W
    var b: W
    var v: V

    def __init__(out self):
        self.a = W(1)
        self.b = W(2)
        self.v = V(10)

    def wv(ref self) -> ref [self] V:
        return self.v

    def go(deinit self):
        ref r = self.wv().b
        el(r, [self.a.id])
        print("e", self.a.id)


def main():
    var s = S()
    s^.go()
