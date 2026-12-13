@fieldwise_init
struct S(Copyable):
    var x: Int

    def __deinit__(deinit self):
        print(self.x)


@fieldwise_init
struct H(Movable):
    var xs: List[Int]
    var s: S


def main():
    var a: List[S] = [S(1)]
    print(10)
    var n = a.__init__()
    print(11)
    var b: List[S] = [S(2)]
    print(20)
    var p = b^.__init__()
    print(21)
    var h = H([1], S(3))
    print(30)
    var q = h.xs.__init__()
    print(31)
    var c: List[List[S]] = [[S(4)]]
    print(40)
    var r = c[0].__init__()
    print(41)
