@fieldwise_init
struct Res(Movable):
    var id: Int

    def __deinit__(deinit self):
        print("drop", self.id)


struct Two(Movable):
    var a: Res
    var b: Res

    def __init__(out self, var a: Res, var b: Res):
        self.a = a^
        self.b = b^


def flag() -> Bool:
    return False


def main():
    var c = flag()
    var t: Two
    if c:
        t.a = Res(3)
        t.b = Res(4)
        var x = t.a^
        var y = t.b^
        print(x.id, y.id)
    else:
        t = Two(Res(5), Res(6))
    print("end")
