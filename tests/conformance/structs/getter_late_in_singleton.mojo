# A literal of one element passed as an Int is its element: the last use of
# a variable in a late subscript inside one ends its life before the getter
# runs, as without the literal.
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


def add(a: Int, b: Int) -> Int:
    return a + b


def argument():
    var c = V(1)
    var r = R()
    print(add([r[c]], 1))


def operand():
    var c = V(2)
    var r = R()
    print([r[c]] + 1)


def index():
    var c = V(3)
    var r = R()
    var ri = I()
    print(r[V(5)] + ri[[r[c]]])


def result() -> Int:
    var c = V(4)
    var r = R()
    return [r[c]]


def assigned():
    var ri = I()
    ri[ri[1]] = [ri[2]]
    ri[[ri[1]]] = [ri[2]]


def main():
    argument()
    operand()
    index()
    print(result())
    assigned()
