@fieldwise_init
struct W(Movable):
    var n: Int

    def __deinit__(deinit self):
        print("del", self.n)


def use(w: W):
    print("use", w.n)


def f(k: Int) -> Int:
    var a = W(1)
    var b = W(2)
    try:
        if k == 1:
            print("ret")
            return 7
        print("on")
    finally:
        print("fin")
        use(b)
    use(b)
    use(a)
    return 0


def main():
    print("got", f(1))
    print("got", f(0))
    print("end")
