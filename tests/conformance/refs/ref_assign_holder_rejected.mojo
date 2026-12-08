struct T(Movable):
    var n: Int

    def __init__(out self, n: Int):
        print("init", n)
        self.n = n

    def __deinit__(deinit self):
        print("drop", self.n)


def g(ref x: T) -> List[T]:
    print("g", x.n)
    return [T(x.n + 100)]


def main():
    var l: List[T] = [T(1)]
    ref f = l
    f = g(l[0])
