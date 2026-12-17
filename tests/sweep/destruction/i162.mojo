struct Mk(Movable):
    var a: Res
    var b: Res

    def __init__(out self, k: Int, var x: Res, var y: Res):
        if k < 0:
            self.a = x^
            self.b = y^
            return
        self.a = Res(1)
        var t = self.a^
        self.a = Res(2)
        self.b = Res(3)
        self.show()
        print(t.id)
        self = Mk(-1, x^, y^)

    def show(self):
        print("show", self.a.id, self.b.id)


def main():
    var m = Mk(0, Res(3), Res(4))
    print(m.a.id)
    var n = Mk(1, Res(5), Res(6))
    print(n.b.id)
