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


def g(var p: W) raises:
    var c = W(5)
    _ = bad()
    use(c)
    use(p)


def f(var p: W) raises:
    var c = W(3)
    g(W(4))
    use(p)
    use(c)


def main():
    var c = W(1)
    try:
        f(W(2))
    except:
        print("caught")
    use(c)
    print("end")
