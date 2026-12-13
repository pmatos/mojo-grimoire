@fieldwise_init
struct Res(Movable):
    var id: Int

    def __deinit__(deinit self):
        print("drop", self.id)


def f(mut x: Res) -> ref [x] Res:
    ref y = x^
    return y


def main():
    var p = Res(4)
    ref r = f(p)
    r.id = 9
    print(p.id)
