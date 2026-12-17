@fieldwise_init
struct W(Copyable):
    var n: Int

    def __deinit__(deinit self):
        print("del", self.n)


def num(ref w: W) -> ref [w] Int:
    return w.n


def rd(w: W) -> Int:
    print("rd", w.n)
    return w.n


def main():
    var w = W(0)
    var u = W(3)
    var xs: List[Int] = [1]
    xs[num(w)] = rd(u)
    print("end")
