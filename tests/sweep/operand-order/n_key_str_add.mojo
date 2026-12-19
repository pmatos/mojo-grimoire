@fieldwise_init
struct K(Movable):
    var v: Int

    def __del__(deinit self):
        print("del K", self.v)


struct S(Movable):
    var a: String

    def __init__(out self):
        self.a = "x"

    def __getitem__(self, k: K) -> String:
        print("sget", k.v)
        return self.a

    def __setitem__(mut self, k: K, v: String):
        print("sset", k.v, v)
        self.a = v


def mk(v: Int) -> K:
    print("mk", v)
    return K(v)


def main():
    var s = S()
    s[mk(1)] += "y"
    print("end", s.a)
