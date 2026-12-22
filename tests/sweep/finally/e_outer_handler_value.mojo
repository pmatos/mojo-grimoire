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
    var c = W(2)
    try:
        try:
            if k == 1:
                _ = bad()
            print("ret")
            return 5
        finally:
            print("fin")
            use(c)
            print("fin2")
    except:
        print("handler")
        use(h)
    return 6


def main():
    print("got", f(0))
    print("got", f(1))
    print("end")
