@fieldwise_init
struct W(Movable):
    var n: Int

    def __deinit__(deinit self):
        print("del", self.n)


def bad() raises -> Int:
    print("raise")
    raise Error("e")


def use(w: W):
    print("use", w.n)


def h(var x: W, k: Int):
    print("h", x.n, k)


def f(var p: W) raises:
    var a = W(5)
    h(W(3), bad())
    use(a)
    use(p)


def main():
    try:
        f(W(1))
    except:
        print("caught")
    print("end")
