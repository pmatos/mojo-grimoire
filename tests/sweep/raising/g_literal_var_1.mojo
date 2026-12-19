@fieldwise_init
struct W(Movable):
    var n: Int

    def __deinit__(deinit self):
        print("del", self.n)


def mk(n: Int) raises -> W:
    print("mk", n)
    if n == 3:
        raise Error("mk")
    return W(n)


def main():
    try:
        var xs: List[W] = [mk(3), mk(6), mk(7)]
        print(len(xs))
    except:
        print("handler")
    print("end")
