@fieldwise_init
struct T(Movable):
    var n: Int

    def __deinit__(deinit self):
        print("del T", self.n)


def take(x: T) -> T:
    print("take", x.n)
    return T(9)


def takeInt(v: Int) -> T:
    print("takeInt", v)
    return T(9)


def main():
    var ws: List[T] = [T(4), T(5)]
    var hs: List[T] = [T(7), T(8)]
    var u = T(3)
    print("other list")
    hs[0] = take(ws[0])
    print("same list")
    hs[1] = take(hs[0])
    print("variable")
    hs[1] = take(u)
    print("field")
    hs[1] = takeInt(hs[0].n)
    print(hs[0].n, hs[1].n)
