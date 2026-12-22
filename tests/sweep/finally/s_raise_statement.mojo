@fieldwise_init
struct W(Movable):
    var n: Int

    def __deinit__(deinit self):
        print("del", self.n)


def mk(n: Int) -> W:
    print("mk", n)
    return W(n)


def f(k: Int) raises -> W:
    try:
        return mk(1)
    finally:
        print("fin")
        if k == 1:
            raise Error("e")


def main():
    for k in range(2):
        try:
            var g = f(k)
            print("got", g.n)
        except:
            print("caught")
    print("end")
