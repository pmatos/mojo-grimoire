def pick(a: S, ref b: S) -> ref [b] S:
    return b


struct S(Movable):
    var n: Int

    def __init__(out self, n: Int):
        print("init", n)
        self.n = n
        if n == 9:
            var o = S(100)
            ref r = pick(self, o)   # pick returns a reference into o
            return S(r.n + 1)

    def __deinit__(deinit self):
        print("del", self.n)


def main():
    var s = S(9)
    print(s.n)
