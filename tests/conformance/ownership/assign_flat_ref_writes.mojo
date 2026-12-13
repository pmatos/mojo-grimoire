@fieldwise_init
struct C(Movable):
    var id: Int

    def __deinit__(deinit self):
        print("drop", self.id)


def main():
    var x = C(1)
    var y = C(2)
    ref r = x
    r = C(3)
    ref s = y
    s = C(4)
    r = C(5)
    print("end", x.id, y.id)
