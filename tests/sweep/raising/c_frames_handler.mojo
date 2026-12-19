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
    try:
        g(W(4))
    except:
        print("f caught")
        use(p)
    raise Error("again")


def main():
    try:
        f(W(2))
    except:
        print("caught")
    print("end")
