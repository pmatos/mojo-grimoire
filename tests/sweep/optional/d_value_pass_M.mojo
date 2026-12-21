struct M(Movable):
    var n: Int

    def __init__(out self, n: Int):
        print("new", n)
        self.n = n

    def __deinit__(deinit self):
        print("del", self.n)

    def bump(mut self):
        self.n += 10


def usem(t: M):
    print("use", t.n)


def takem(var t: M):
    print("take", t.n)


def main():
    var o: Optional[M] = M(1)
    usem(o.value())
    takem(o.value())
