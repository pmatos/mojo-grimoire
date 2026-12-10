@fieldwise_init
struct T(Movable):
    var n: Int

    def __bool__(deinit self) -> Bool:
        print("bool", self.n)
        return self.n != 0

    def __deinit__(deinit self):
        print("del", self.n)


def main():
    var a = T(1)
    if a^:
        print("body")
    print("after")
