@fieldwise_init
struct T:
    var n: Int

    def __deinit__(deinit self):
        print("del", self.n)


def main():
    var t = T(1)
    print(t.n)
    try:
        print("body")
    finally:
        print("cleanup")
        t = T(2)
    print("after")
    print(t.n)
