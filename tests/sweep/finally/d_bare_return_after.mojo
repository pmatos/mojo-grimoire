@fieldwise_init
struct W(Movable):
    var n: Int

    def __deinit__(deinit self):
        print("del", self.n)


def use(w: W):
    print("use", w.n)


def f(k: Int):
    var a = W(1)
    var b = W(2)
    try:
        if k == 1:
            return
        print("on")
    finally:
        print("fin")
        use(a)
    use(a)
    use(b)


def main():
    f(1)
    f(0)
    print("end")
