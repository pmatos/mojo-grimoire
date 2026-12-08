struct D(Copyable):
    var k: Int

    def __init__(out self, k: Int):
        self.k = k

    def __deinit__(deinit self):
        print("del", self.k)


def rd(d: D) -> Int:
    return 0




def f(k: Int) -> Int:
    print("f", k)
    return k


def g(k: Int) -> Int:
    print("g", k)
    return k


def main():
    var a = D(1)
    var b = D(2)
    var xs: List[Int] = [1, 2]
    xs[rd(a)] = g(rd(b))
    print(xs[0])
