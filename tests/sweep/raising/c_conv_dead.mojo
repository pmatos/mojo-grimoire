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


def f(var p: W, r: W, mut u: W, var s: W) raises:
    var a = W(5)
    use(s)
    use(p)
    _ = bad()
    use(r)
    use(u)
    use(a)


def main():
    var r = W(2)
    var u = W(3)
    try:
        f(W(1), r, u, W(4))
    except:
        print("caught")
    use(u)
    use(r)
    print("end")
