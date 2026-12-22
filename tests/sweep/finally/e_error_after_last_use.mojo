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
        print("on")
    finally:
        print("fin")
        use(a)
        print("fin2")
    use(a)
    use(b)
    return 6


def main():
    for k in range(2):
        try:
            print("got", f(k))
        except:
            print("caught")
