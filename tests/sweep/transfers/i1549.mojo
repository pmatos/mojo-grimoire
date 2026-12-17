struct C(ImplicitlyCopyable, RegisterPassable):
    var n: Int

    def __init__(out self, n: Int):
        self.n = n

    def __deinit__(deinit self):
        print("del C", self.n)


def main():
    var q = C(1)
    var z = q
    print(z.n)
