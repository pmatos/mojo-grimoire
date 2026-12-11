def never_taken() -> Bool:
    return False


@fieldwise_init
struct D(Movable):
    var n: Int

    def __deinit__(deinit self):
        print("del", self.n)


@fieldwise_init
struct T(Movable):
    var n: Int

    def __bool__(self) -> Bool:
        print("bool", self.n)
        return self.n != 0

    def __deinit__(deinit self):
        print("del T", self.n)


def f(k: Int) -> Int:
    print("f", k)
    return k


def mk(k: Int, tag: Int) -> List[D]:
    print("mk", tag)
    var r = List[D]()
    var i = 0
    while i < k:
        if never_taken(): continue
        r.append(D(tag + i))
        i += 1
    return r^


def main():
    var r = mk(1, 10) and mk(1, 20)
    print("r", len(r))
    var s = mk(0, 30) or mk(1, 40)
    print("s", len(s))
    var u = mk(1, 50) or mk(1, 60)
    print("u", len(u))
    print(len(mk(1, 70) and mk(2, 80)))
    print(not mk(1, 90))
    print(mk(1, 100) and f(0))
    print(f(1) and mk(1, 110))
    if mk(1, 120):
        print("in")
    if mk(1, 130) and mk(1, 140):
        print("both")
    print(not (mk(1, 150) and mk(1, 160)))
    var a = mk(1, 170)
    print(a and f(1))
    var t = T(1)
    print(mk(1, 180) and t)
    var w = T(0)
    print(w or mk(1, 190))
    var k = 0
    var b = mk(1, 200)
    print(k and b)
    var c = mk(1, 210)
    var d = mk(0, 220)
    var cd = c^ and d^
    print(len(cd))
    var h = mk(1, 230)
    if h:
        print("h")
    var p = mk(1, 240)
    while p:
        print("pop")
        _ = p.pop()
    print("end")
