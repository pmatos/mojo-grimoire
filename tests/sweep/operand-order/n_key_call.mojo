@fieldwise_init
struct K(Movable):
    var v: Int

    def __del__(deinit self):
        print("del K", self.v)


struct S(Movable):
    var a: Int

    def __init__(out self):
        self.a = 5

    def __getitem__(self, k: K) -> Int:
        print("sget", k.v)
        return self.a

    def __setitem__(mut self, k: K, v: Int):
        print("sset", k.v, v)
        self.a = v


def mk(v: Int) -> K:
    print("mk", v)
    return K(v)


def inc(mut x: Int, y: Int):
    print("inc", x, y)
    x += y


def main():
    var s = S()
    var d = K(7)
    inc(s[mk(1)], 2)
    print(s.a)
    inc(s[d], 3)
    print("end", s.a)
