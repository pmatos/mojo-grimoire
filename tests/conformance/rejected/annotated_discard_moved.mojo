struct M(Movable):
    var n: Int

    def __init__(out self, n: Int):
        self.n = n

    def __deinit__(deinit self):
        print("del M", self.n)


def main():
    var a = M(1)
    var b = a^
    _: M = a
    print("end")
