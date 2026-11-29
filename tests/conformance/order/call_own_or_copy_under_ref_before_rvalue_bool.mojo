@fieldwise_init
struct T(Copyable):
    var n: Int

    def __bool__(mut self) -> Bool:
        return self.n > 0


def same(ref x: T) -> ref [x] T:
    return x


def main():
    var t1 = T(1)
    var t2 = T(2)
    var bv = True
    print(same(t1 or t2) or bv)
