struct CQ(Copyable, Movable):
    var n: Int

    def __init__(out self, n: Int):
        self.n = n

    def __deinit__(deinit self):
        print(self.n)


def main() raises:
    var s = Dict[Int, CQ]()
    for i in range(20): s[i] = CQ(i)
    for i in range(12): _ = s.pop(i)
    print("copy")
    var f = s.copy()
    s.clear()
    print("copied")
    f.clear()
    print("end")
