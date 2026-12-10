@fieldwise_init
struct T(Movable):
    var v: Int

    def __deinit__(deinit self):
        print("drop", self.v)


def pz(x: T) -> Int:
    print("pz", x.v)
    return x.v


def main():
    var xs: Array[Int, 3] = [10, 20, 30]
    var a = T(1)
    print(xs[pz(a)])
    print("end")
