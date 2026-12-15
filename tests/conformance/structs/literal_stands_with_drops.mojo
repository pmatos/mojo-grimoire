# A literal that initializes a value builds the literals among its elements
# in their turn, also when a place among them dies there, and in a discard
# with a type.
struct V:
    var v: Int

    def __init__(out self, v: Int):
        self.v = v

    def __deinit__(deinit self):
        print("del", self.v)


struct Box:
    var f: List[Int]

    def __init__(out self):
        self.f = []


struct G:
    var v: Int

    def __init__(out self):
        self.v = 0

    def __getitem__(self, i: Int) -> Int:
        print("get", i, self.v)
        return i

    def __setitem__(mut self, i: Int, v: Int):
        self.v = v


def rd(a: V) -> Int:
    return a.v


def bump(mut x: Int) -> Int:
    x += 1
    return x


def take(var b: List[Int]) -> List[Int]:
    print("take", b)
    return b^


def declared():
    var c = V(1)
    var d = V(2)
    var y: List[Int] = [[c.v], rd(c), d.v]
    print(y)


def returned() -> List[Int]:
    var c = V(3)
    var d = V(4)
    return [[c.v], rd(c), d.v]


def field():
    var c = V(5)
    var d = V(6)
    var b = Box()
    b.f = [[c.v], rd(c), d.v]
    print(b.f)


def element():
    var c = V(7)
    var d = V(8)
    var xss: List[List[Int]] = [[0]]
    xss[0] = [[c.v], rd(c), d.v]
    print(xss)


def changed():
    var x = 1
    var d = V(9)
    var y: List[Int] = [[x], bump(x), d.v]
    print(y, x)


def discarded():
    var c = V(10)
    _: List[List[Int]] = [[c.v], [rd(c)]]
    var b: List[Int] = [1, 2]
    _: List[List[Int]] = [[b[0]], take(b^)]
    var g = G()
    _: List[Int] = [1, g[1], bump(g.v)]
    _: List[List[Int]] = [[g[2]], [bump(g.v)], [g[3]]]
    print("end")


def main():
    declared()
    print(returned())
    field()
    element()
    changed()
    discarded()
