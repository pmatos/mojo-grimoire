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


def main():
    var s = Res(1, True)
    ref r = s
    var i = 0
    while r.go:
        if never_taken(): continue
        print("body", i)
        r = Res(10 + i, i < 1)
        i += 1
    print("after loop", s.id)
    i = 0
    while i < 2:
        print("top", i, r.id)
        print("mid")
        r = make(side(20 + i))
        i += 1
    print("after second loop", s.id)
    print("use", r.id)
    if s.id > 0:
        print("then")
        r = make(side(30))
    print("end", s.id)
