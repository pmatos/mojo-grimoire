def never_taken() -> Bool:
    return False


struct Res(Movable):
    var id: Int
    var go: Bool

    def __init__(out self, id: Int, go: Bool):
        print("init", id)
        self.id = id
        self.go = go

    def __deinit__(deinit self):
        print("drop", self.id)


def peek(r: Res) -> Int:
    print("peek", r.id)
    return r.id


def side(k: Int) -> Int:
    print("side", k)
    return k


def make(k: Int) -> Res:
    print("make", k)
    return Res(k, True)


struct Box(Movable):
    var r: Res
    var k: Int

    def __init__(out self, var r: Res, k: Int):
        self.r = r^
        self.k = k

    def __deinit__(deinit self):
        print("drop box", self.k)

    def reset(mut self):
        self = Box(Res(self.r.id + 1, False), self.k + 1)

    def after_print(mut self):
        print("use", self.k)
        print("mid")
        self = Box(make(side(5)), 5)
        print("after_print end")

    def again(mut self):
        var i = 0
        while self.k < 8:
            if never_taken(): continue
            print("again", i)
            self = Box(Res(20 + i, False), self.k + 1)
            i += 1

    def with_arg(mut self, mut o: Res):
        print("use", self.k, o.id)
        self = Box(Res(30, False), side(9))
        o = make(side(31))
        print("with_arg end")


def main():
    var bx = Box(Res(1, True), 1)
    bx.reset()
    print("main", bx.k, bx.r.id)
    bx.after_print()
    print("main", bx.k, bx.r.id)
    bx.again()
    print("main", bx.k, bx.r.id)
    var o = Res(40, True)
    bx.with_arg(o)
    print("main", bx.k, o.id)
    print("end")
