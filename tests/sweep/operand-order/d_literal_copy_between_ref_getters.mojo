struct C(ImplicitlyCopyable):
    var n: Int

    def __init__(out self, n: Int):
        self.n = n

    def __deinit__(deinit self):
        print("del", self.n)


struct Z(Movable):
    var c: C

    def __init__(out self, n: Int):
        self.c = C(n)

    def __getitem__(ref self, i: Int) -> ref [self] C:
        print("getZ")
        return self.c

    def __setitem__(mut self, i: Int, v: C):
        pass

    def __deinit__(deinit self):
        print("del Z")


def main():
    var a = C(1)
    var z = Z(2)
    var r = [z[0], a, z[0]]
    print(len(r))
