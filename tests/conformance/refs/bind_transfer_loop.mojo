@fieldwise_init
struct Res(Movable):
    var id: Int

    def __deinit__(deinit self):
        print("drop", self.id)


def main():
    var p = Res(1)
    while p.id < 3:
        ref r = p^
        r.id += 1
    print(p.id)
