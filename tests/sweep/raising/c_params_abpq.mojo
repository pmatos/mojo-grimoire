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


def f(var p: W, var q: W) raises:
    var a = W(5)
    var b = W(6)
    _ = bad()
    use(a)
    use(b)
    use(p)
    use(q)


def main():
    try:
        f(W(1), W(2))
    except:
        print("caught")
    print("end")
