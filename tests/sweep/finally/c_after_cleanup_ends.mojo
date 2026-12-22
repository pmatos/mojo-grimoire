@fieldwise_init
struct W(Movable):
    var n: Int

    def __deinit__(deinit self):
        print("del", self.n)


def use(w: W):
    print("use", w.n)


def bad() raises -> Int:
    print("raise")
    raise Error("e")


def f(k: Int) raises -> Int:
    var a = W(1)
    var b = W(2)
    try:
        if k == 1:
            _ = bad()
        if k == 2:
            return 5
    finally:
        print("fin")
        use(a)
    use(a)
    use(b)
    return 0


def main():
    for k in range(3):
        try:
            print("got", f(k))
        except:
            print("caught")
