# An element `[r[c]]` of a literal passed as an argument or compared is its
# element: the last use of `c` ends its life before the getter runs. In a
# literal that initializes a variable it is built in its turn.
struct V(ImplicitlyCopyable):
    var v: Int

    def __init__(out self, v: Int):
        self.v = v

    def __del__(deinit self):
        print("del", self.v)


struct R(Movable):
    var n: Int

    def __init__(out self):
        self.n = 0

    def __getitem__(self, var a: V) -> Int:
        print("get", a.v)
        return a.v

    def __setitem__(mut self, var a: V, v: Int):
        print("set", a.v, v)
        self.n = v


struct I(Movable):
    var n: Int

    def __init__(out self):
        self.n = 0

    def __getitem__(self, i: Int) -> Int:
        print("geti", i)
        return i

    def __setitem__(mut self, i: Int, v: Int):
        print("seti", i, v)
        self.n = v


def first(xs: List[Int], b: Int) -> Int:
    return xs[0] + b


def argument():
    var c = V(1)
    var r = R()
    print(first([[r[c]], 1], 2))


def compared():
    var c = V(2)
    var r = R()
    var ri = I()
    var xs: List[Int] = [2, 3]
    print(xs == [[r[c]], [ri[3]]])


def nested():
    var c = V(3)
    var d = V(4)
    var r = R()
    print(first([[r[c]]], first([[r[d]], 1], 5)))


def standing():
    var c = V(5)
    var r = R()
    var ri = I()
    var xs: List[Int] = [[r[c]], [ri[6]]]
    print(xs)


def main():
    argument()
    compared()
    nested()
    standing()
