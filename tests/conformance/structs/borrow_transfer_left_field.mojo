@fieldwise_init
struct S(ImplicitlyCopyable):
    var n: Int

    def __bool__(var self) -> Bool:
        print("bool", self.n)
        return self.n > 0

    def __deinit__(deinit self):
        print("del", self.n)


@fieldwise_init
struct T(Movable):
    var s: S


def main():
    var t = T(S(3))
    print(t.s^ and True)
    print(t.s.n)
