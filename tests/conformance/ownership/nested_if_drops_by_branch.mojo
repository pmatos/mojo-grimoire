@fieldwise_init
struct Res(Movable):
    var id: Int

    def __deinit__(deinit self):
        print("drop", self.id)


def show(r: Res):
    print("show", r.id)


def consume(var r: Res):
    print("consume", r.id)


def run(x: Int):
    var a = Res(1)
    var b = Res(2)
    var c = Res(3)
    if x > 0:
        show(a)
        if x > 1:
            show(b)
            if x > 2:
                consume(c^)
            else:
                show(c)
            print("inner")
        else:
            print("no b")
        print("mid")
    else:
        show(c)
    print("end")


def main():
    run(3)
    run(1)
