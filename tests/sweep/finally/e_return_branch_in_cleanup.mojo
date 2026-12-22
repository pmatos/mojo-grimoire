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
        if k > 0:
            return 5
        print("on")
    finally:
        print("fin")
        if k == 2:
            use(a)
        else:
            print("else")
        print("fin2")
    use(a)
    use(b)
    return 6


def main():
    print("got", f(0))
    print("got", f(1))
    print("got", f(2))
    print("end")
