@fieldwise_init
struct W(Movable):
    var n: Int

    def __deinit__(deinit self):
        print("del", self.n)


def use(w: W):
    print("use", w.n)


def f(n: Int) -> Int:
    var a = W(1)
    var b = W(2)
    try:
        for i in range(n):
            if i == 1:
                return i
            use(b)
    finally:
        print("fin")
        use(a)
    return 9


def main():
    print("got", f(3))
    print("got", f(1))
    print("end")
