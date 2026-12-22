struct L(Movable):
    var l: List[Int]
    var n: Int

    def __init__(out self, n: Int):
        self.l = [n, n + 1, n + 2, n + 3]
        self.n = n

    def __deinit__(deinit self):
        print("del L", self.n)


def main():
    var h = L(1)
    var a = h.l[1:]
    h.l.append(5)
    print(a)
