@fieldwise_init
struct Res(Movable):
    var id: Int

    def __deinit__(deinit self):
        print("drop", self.id)


def show(r: Res):
    print("show", r.id)


def consume(var r: Res):
    print("consume", r.id)


def pick(n: Int) -> Int:
    var a = Res(1)
    var b = Res(2)
    if n > 0:
        if n > 1:
            show(a)
            return 2
        show(b)
        return 1
    print("none")
    return 0


def main():
    print(pick(0))
    print(pick(1))
    print(pick(2))
