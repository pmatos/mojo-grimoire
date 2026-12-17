@fieldwise_init
struct C(ImplicitlyCopyable):
    var n: Int

    def __deinit__(deinit self):
        print("del", self.n)


def pick(ref a: C, ref b: C) -> ref [a, b] C:
    return b


def main():
    var a = C(1)
    var b = C(2)
    print(pick(a, b).n + 1)
