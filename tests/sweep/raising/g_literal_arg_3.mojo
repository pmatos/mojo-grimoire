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


def count(var xs: List[W]) -> Int:
    return len(xs)


def main():
    try:
        print(count([mk(5), mk(6), mk(3)]))
    except:
        print("handler")
    print("end")
