struct M(Movable):
    var n: Int

    def __init__(out self, n: Int):
        print("new", n)
        self.n = n

    def __deinit__(deinit self):
        print("del", self.n)

    def bump(mut self):
        self.n += 10


def f() -> Optional[M]:
    return M(1)


def main():
    var x = f().take()
    print("e", x.n)
