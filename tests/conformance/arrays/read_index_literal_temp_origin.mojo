@fieldwise_init
struct T(Movable):
    var v: Int

    def __deinit__(deinit self):
        print("drop", self.v)


def same(ref x: T) -> ref [x] T:
    return x


def pz(x: T) -> Int:
    print("pz", x.v)
    return x.v


def mk(n: Int) -> T:
    print("mk", n)
    return T(n)


def main():
    var a: Array[Int, 3] = [10, 20, 30]
    print(a[[pz(same(mk(1)))]])
    print("end")
