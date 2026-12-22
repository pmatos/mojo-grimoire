@fieldwise_init
struct W(Movable):
    var n: Int

    def __deinit__(deinit self):
        print("del", self.n)


def use(w: W):
    print("use", w.n)


def f():
    var a = W(1)
    var b = W(2)
    try:
        print("try")
        return
    finally:
        print("fin")
        use(a)


def main():
    f()
    print("end")
