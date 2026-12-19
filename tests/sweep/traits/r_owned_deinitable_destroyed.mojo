trait K(Deinitable):
    def f(self) -> Int:
        ...


@fieldwise_init
struct S(K):
    var n: Int

    def f(self) -> Int:
        return self.n

    def __del__(deinit self):
        print("del", self.n)


def g[T: K](var x: T) -> Int:
    print("in")
    return x.f()


def main():
    print(g(S(8)))
    print("end")
