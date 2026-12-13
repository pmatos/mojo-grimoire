struct T(Copyable):
    var n: Int

    def __init__(out self, n: Int):
        self.n = n

    def __deinit__(deinit self):
        print("del", self.n)


def main():
    var xs = List[T]()
    xs.append(T(1))
    xs.append(T(2))
    xs.append(T(3))
    print("s")
    var a = xs[2:0:1]
    print("t")
    print(len(a))
    print("e")
