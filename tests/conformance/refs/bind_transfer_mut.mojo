@fieldwise_init
struct Res(Movable):
    var id: Int

    def __deinit__(deinit self):
        print("drop", self.id)


def f(mut p: Res):
    ref q = p^
    q.id = 9


def main():
    var a = Res(4)
    f(a)
    print(a.id)
