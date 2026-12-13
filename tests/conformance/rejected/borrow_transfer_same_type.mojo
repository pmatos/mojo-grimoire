@fieldwise_init
struct S(ImplicitlyCopyable):
    var n: Int

    def __bool__(self) -> Bool:
        print("bool", self.n)
        return self.n > 0

    def __deinit__(deinit self):
        print("del", self.n)


def main():
    var a = S(3)
    var r = a^ or S(4)
    print("mid")
    print(a.n)
