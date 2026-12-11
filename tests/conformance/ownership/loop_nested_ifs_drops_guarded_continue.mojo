def never_taken() -> Bool:
    return False


@fieldwise_init
struct Res(Movable):
    var id: Int

    def __deinit__(deinit self):
        print("drop", self.id)


def show(r: Res):
    print("show", r.id)


def consume(var r: Res):
    print("consume", r.id)


def main():
    var a = Res(1)
    var b = Res(2)
    var i = 0
    while i < 3:
        if never_taken(): continue
        if i > 0:
            if i > 1:
                show(b)
            else:
                show(a)
        else:
            print("zero")
        i += 1
    print("after")
