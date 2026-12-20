@fieldwise_init
struct S(Writable):
    var n: Int

    def write_to(self, mut w: Some[Writer]):
        w.write(self.n)

    def __deinit__(deinit self):
        print("del", self.n)


def main():
    print(S(2))
    print("after")
