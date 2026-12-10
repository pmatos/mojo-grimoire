struct M(Movable):
    var n: Int

    def __init__(out self, n: Int):
        self.n = n

    def __deinit__(deinit self):
        print("del M", self.n)


def main():
    var a = M(1)
    _: M = a
    _: M = a
    var _: M = a
    print(a.n)
    var b = M(2)
    _: M = b^
    print(b.n)
    var c = M(3)
    var _: M = c^
    var d = c^
    print(d.n)
    var e = M(4)
    _: M = e
    print("end")
