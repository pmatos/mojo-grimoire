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


def test_only(mut r: Res):
    var i = 0
    while r.go:
        if never_taken(): continue
        print("body", i)
        r = Res(10 + i, i < 1)
        i += 1
    print("test_only end", i)


def body_reads(mut r: Res):
    var i = 0
    while i < 2:
        print("it", i, r.id)
        r = Res(20 + i, False)
        i += 1
    print("body_reads end")


def in_branch(mut r: Res):
    var i = 0
    while i < 3:
        if i == 1:
            r = make(side(30 + i))
        else:
            print("it", i, r.id)
        i += 1
    print("in_branch end")


def returns_early(mut r: Res):
    var i = 0
    while i < 3:
        print("top", i)
        if i == 1:
            return
        r = make(side(40 + i))
        i += 1
    print("returns_early end")


def main():
    var r = Res(1, True)
    test_only(r)
    print("main", r.id)
    body_reads(r)
    print("main", r.id)
    in_branch(r)
    print("main", r.id)
    returns_early(r)
    print("main", r.id)
    print("end")
