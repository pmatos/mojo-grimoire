@fieldwise_init
struct T(ImplicitlyCopyable):
    var n: Int

    def __bool__(deinit self) -> Bool:
        print("bool", self.n)
        return self.n != 0

    def __deinit__(deinit self):
        print("del", self.n)


def main():
    var a = T(1)
    if a:
        print("body")
    var k = 0
    var c = T(1)
    while c and k < 2:
        k += 1
    print("k", k, "c", c.n)
