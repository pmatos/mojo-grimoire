@fieldwise_init
struct T(ImplicitlyCopyable):
    var n: Int

    def take(deinit self) -> Int:
        print("take", self.n)
        return self.n

    def __deinit__(deinit self):
        print("del", self.n)


def main():
    var a = T(2)
    print("before")
    print(a.take())
    print("after")
    print(a.n)
