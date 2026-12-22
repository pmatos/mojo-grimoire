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
    try:
        print("try")
        return a.n + b.n
    finally:
        print("fin")
        use(b)


def main():
    print("got", f())
    print("end")
