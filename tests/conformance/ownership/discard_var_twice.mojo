struct M(Movable):
    var n: Int

    def __init__(out self, n: Int):
        self.n = n

    def __deinit__(deinit self):
        print("del M", self.n)


def main():
    var _ = M(1)
    var _ = M(2)
    print("end")
