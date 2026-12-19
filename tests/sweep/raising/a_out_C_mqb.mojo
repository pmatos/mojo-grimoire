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


def f() raises:
    var q = W(1)
    var b = W(2)
    var m = W(3)
    _ = bad()
    use(m)
    use(q)
    use(b)


def main():
    try:
        f()
    except:
        print("caught")
    print("end")
