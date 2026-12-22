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

    def bump(mut self):
        self.n += 10


def main() raises:
    var d = Dict[Int, T]()
    for i in range(12): d[i] = T(i)
    print("copy")
    var f = d.copy()
    print("or")
    var g = d | {40: T(40)}
    print("clear")
    d.clear()
    print("end", len(f), len(g))
