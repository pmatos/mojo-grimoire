@fieldwise_init
struct W(ImplicitlyCopyable):
    var n: Int

    def __deinit__(deinit self):
        print("drop", self.n)


def inspect(var a: W, ref xs: List[W], w: W):
    print(w.n)


def main():
    var a = W(3)
    var xs: List[W] = [W(4)]
    ref w = xs[0]
    inspect(a, xs, w)
