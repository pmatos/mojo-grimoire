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
    var c = Res(3)
    var i = 0
    while i < 2:
        if never_taken(): continue
        if i == 1:
            var j = 0
            while j < 2:
                if j == 0:
                    show(b)
                j += 1
            show(c)
        else:
            show(a)
        i += 1
    print("end")
