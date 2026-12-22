from std.collections import Set


struct KP(Copyable, Movable, Hashable, Equatable):
    var n: Int

    def __init__(out self, n: Int):
        self.n = n

    def __deinit__(deinit self):
        print(self.n)


def main() raises:
    var d = Set[KP]()
    for i in range(20): d.add(KP(i))
    print("#")
    d.clear()
    print("##")
