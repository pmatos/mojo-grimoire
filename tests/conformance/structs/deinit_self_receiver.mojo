@fieldwise_init
struct T(ImplicitlyCopyable):
    var n: Int

    def __bool__(deinit self) -> Bool:
        print("bool", self.n)
        return self.n != 0

    def __deinit__(deinit self):
        print("del", self.n)


def f(t: T) -> Bool:
    return t.__bool__()


def main():
    var a = T(2)
    print(f(a))
