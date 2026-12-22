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


def f(k: Int) -> Int:
    var h = W(1)
    try:
        for i in range(3):
            use(h)
            if i == k:
                return i
            _ = bad()
    except:
        use(h)
    return 6


def main():
    print("got", f(0))
    print("got", f(1))
    print("end")
