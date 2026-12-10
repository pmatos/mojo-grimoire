struct M(Movable):
    var n: Int
    def __init__(out self, n: Int):
        self.n = n
    def __deinit__(deinit self):
        print("del M", self.n)
    def __bool__(self) -> Bool:
        return self.n > 0


def main():
    var a = M(1)
    var c = a^
    var _ = c.n
    print(c.n)
