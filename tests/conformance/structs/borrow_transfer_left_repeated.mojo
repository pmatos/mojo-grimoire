@fieldwise_init
struct S(ImplicitlyCopyable):
    var n: Int

    def __bool__(var self) -> Bool:
        print("bool", self.n)
        return self.n > 0

    def __deinit__(deinit self):
        print("del", self.n)


def main():
    var a = S(3)
    var x = (a^ or False) and (a^ or False)
    print(x, a.n)
