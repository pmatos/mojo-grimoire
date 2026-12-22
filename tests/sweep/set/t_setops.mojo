from std.collections import Set


struct KP(Copyable, Movable, Hashable, Equatable):
    var n: Int

    def __init__(out self, n: Int):
        self.n = n

    def __deinit__(deinit self):
        print(self.n)


def main() raises:
    var a = Set[KP]()
    for i in range(20): a.add(KP(i))
    var b = Set[KP]()
    for i in range(10, 40): b.add(KP(i))
    var o = a | b
    var n = a & b
    var s = a - b
    var x = a ^ b
    print("#"); o.clear(); print("##")
    print("#"); n.clear(); print("##")
    print("#"); s.clear(); print("##")
    print("#"); x.clear(); print("##")
    print("#"); a.clear(); print("##")
