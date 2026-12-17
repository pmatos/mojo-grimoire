@fieldwise_init
struct C(ImplicitlyCopyable):
    var n: Int

    def __deinit__(deinit self):
        print("del", self.n)


def two(ref a: C, ref b: C) -> ref [a, b] Int:
    return b.n


def main():
    var a = C(1)
    var b = C(2)
    print(a.n + two(a, b))
