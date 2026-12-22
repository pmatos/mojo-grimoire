struct KM(Movable, Hashable, Equatable):
    var n: Int

    def __init__(out self, n: Int):
        print("newk", n)
        self.n = n

    def __deinit__(deinit self):
        print("delk", self.n)


def main() raises:
    var d = {KM(1)}
    print(len(d))
