from std.memory import ArcPointer


struct T(ImplicitlyCopyable):
    var n: Int

    def __init__(out self, n: Int):
        print("new", n)
        self.n = n

    def __init__(out self, *, copy: Self):
        print("copy", copy.n)
        self.n = copy.n + 100

    def __deinit__(deinit self):
        print("del", self.n)


struct B(Movable):
    var x: T
    var y: T
    var l: List[Int]

    def __init__(out self, n: Int):
        self.x = T(n)
        self.y = T(n + 1)
        self.l = [n, n + 1]


struct S:
    var a: ArcPointer[B]

    def __init__(out self):
        self.a = ArcPointer(B(1))

    def add(self, x: Int):
        var t = Pointer(to=self.a[].l)
        t[].append(x)


def main():
    var s = S()
    s.add(3)
    print(s.a[].l)
