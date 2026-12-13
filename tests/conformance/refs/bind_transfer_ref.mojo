@fieldwise_init
struct Res(Movable):
    var id: Int

    def __deinit__(deinit self):
        print("drop", self.id)


def f(ref p: Res):
    ref r = p^
    print(r.id)


def main():
    var a: Res = Res(4)
    f(a)
