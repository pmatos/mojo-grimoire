struct C(ImplicitlyCopyable):
    var n: Int

    def __init__(out self, n: Int):
        print("cinit", n)
        self.n = n

    def __deinit__(deinit self):
        print("cdel", self.n)


def main():
    var c = C(1)
    ref q = c
    print("mid")
    q = c.copy()
