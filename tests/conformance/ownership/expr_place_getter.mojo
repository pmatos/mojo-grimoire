@fieldwise_init
struct Res(Movable):
    var id: Int

    def __deinit__(deinit self):
        print("drop", self.id)


@fieldwise_init
struct G(Movable):
    var id: Int

    def __getitem__(self, i: Int) -> Res:
        print("getitem", i)
        return Res(self.id + i)

    def __deinit__(deinit self):
        print("del G", self.id)


def main():
    var g = G(10)
    g[1]
    print("mid")
