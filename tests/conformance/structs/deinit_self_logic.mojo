@fieldwise_init
struct T(ImplicitlyCopyable):
    var n: Int

    def __bool__(deinit self) -> Bool:
        print("bool", self.n)
        return self.n != 0

    def __deinit__(deinit self):
        print("del", self.n)


def main():
    var a = T(0)
    var b = T(2)
    var res = a or b
    print("res", res.n)
    var c = T(0)
    var d = T(3)
    var res2 = c or d
    print("res2", res2.n)
    print(not b)
