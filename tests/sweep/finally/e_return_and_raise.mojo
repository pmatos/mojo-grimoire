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
    var c = W(3)
    try:
        if k == 1:
            return 5
        if k == 2:
            _ = bad()
        use(c)
    finally:
        print("fin")
        use(a)
        print("fin2")
    use(b)
    return 6


def main():
    for k in range(3):
        try:
            print("got", f(k))
        except:
            print("caught")
