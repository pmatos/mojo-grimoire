struct Res(Movable):
    var id: Int

    def __init__(out self, id: Int):
        self.id = id

    def __lt__(self, other: Res) -> Bool:
        print("lt", self.id, other.id)
        return self.id < other.id

    def check(var self) -> Bool:
        return self < Res(9)

    def check_moved(var self) -> Bool:
        return self^ < Res(8)

    def __deinit__(deinit self):
        print("drop", self.id)


struct Pair:
    var a: Res
    var b: Res

    def __init__(out self, var a: Res, var b: Res):
        self.a = a^
        self.b = b^

    def __deinit__(deinit self):
        var l = Res(3)
        print(self.a < l)
        print("in deinit")


struct Holder:
    var n: Int

    def __init__(out self, var p: Res):
        self.n = p.id
        print(p < Res(7))
        print("in init")


def main():
    var s = Res(1)
    print(s^.check())
    var t = Res(2)
    print(t^.check_moved())
    var pr = Pair(Res(4), Res(5))
    print(pr.b.id)
    var h = Holder(Res(6))
    print(h.n)
    print("end")
