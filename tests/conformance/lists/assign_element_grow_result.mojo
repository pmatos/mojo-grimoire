@fieldwise_init
struct T(Movable):
    var n: Int

    def __deinit__(deinit self):
        print("del T", self.n)


def grow(mut xs: List[T], v: Int) -> T:
    print("grow", v)
    xs.append(T(v))
    return T(100 + v)


def main():
    var hs: List[T] = [T(7), T(8)]
    hs[0] = grow(hs, 1)
    print(hs[0].n, len(hs))
