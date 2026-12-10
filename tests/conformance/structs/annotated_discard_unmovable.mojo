struct N:
    var n: Int

    def __init__(out self, n: Int):
        self.n = n

    def __deinit__(deinit self):
        print("del N", self.n)


def main():
    var a = N(1)
    _: N = N(2)
    _: N = a
    var b = N(3)
    var _: N = b
    var _: N = N(4)
    print("end")
