@fieldwise_init
struct W(Movable):
    var n: Int

    def __deinit__(deinit self):
        print("del", self.n)


def first(ref a: W, ref b: W) -> ref [a] W:
    return a


def main():
    var w = W(2)
    var v = W(1)
    _ = first(v, w)
    print("end")
