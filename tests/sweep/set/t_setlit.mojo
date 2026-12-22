struct KP(Copyable, Movable, Hashable, Equatable):
    var n: Int

    def __init__(out self, n: Int):
        self.n = n

    def __deinit__(deinit self):
        print(self.n)


def main() raises:
    var d = {KP(0), KP(1), KP(2), KP(3), KP(4), KP(5), KP(6), KP(7), KP(8), KP(9), KP(10), KP(11), KP(12), KP(13), KP(14), KP(15)}
    print("#")
    var f = d.copy()
    d.clear()
    print("##")
    print("#")
    f.clear()
    print("##")
