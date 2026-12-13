@fieldwise_init
struct S(ImplicitlyCopyable):
    var n: Int

    def __bool__(deinit self) -> Bool:
        print("bool", self.n)
        return self.n > 0

    def __deinit__(deinit self):
        print("del", self.n)


def main():
    var a = S(3)
    print(a^ or False)
    print("mid")
    print(a.n)
