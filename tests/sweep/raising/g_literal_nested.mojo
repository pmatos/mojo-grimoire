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
        var xs: List[List[W]] = [[mk(4), mk(5)], [mk(6), mk(3)]]
        print(len(xs))
    except:
        print("handler")
    print("end")
