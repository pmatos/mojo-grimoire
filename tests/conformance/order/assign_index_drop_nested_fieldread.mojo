struct K(Copyable):
    var k: Int

    def __init__(out self, k: Int):
        self.k = k


struct D(Copyable):
    var id: Int
    var inner: K

    def __init__(out self, id: Int, k: Int):
        self.id = id
        self.inner = K(k)

    def __deinit__(deinit self):
        print("del", self.id)


def f(k: Int) -> Int:
    print("f", k)
    return k


def main():
    var d = D(1, 0)
    var xs: List[Int] = [1, 2]
    xs[d.inner.k] = f(7)
    print(xs[0])
