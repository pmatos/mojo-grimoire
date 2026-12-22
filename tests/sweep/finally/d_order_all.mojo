@fieldwise_init
struct W(Movable):
    var n: Int

    def __deinit__(deinit self):
        print("del", self.n)


def use(w: W):
    print("use", w.n)


def f() -> Int:
    var a = W(1)
    var b = W(2)
    var c = W(3)
    try:
        print("try")
        return 7
    finally:
        print("fin")
        use(b)
        use(c)
        use(a)


def main():
    print("got", f())
    print("end")
