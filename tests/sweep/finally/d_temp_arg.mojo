@fieldwise_init
struct W(Movable):
    var n: Int

    def __deinit__(deinit self):
        print("del", self.n)


def use(w: W):
    print("use", w.n)


def twice(w: W) -> Int:
    print("twice", w.n)
    return w.n * 2


def f() -> Int:
    var a = W(1)
    try:
        return twice(W(5)) + a.n
    finally:
        print("fin")
        use(a)


def main():
    print("got", f())
    print("end")
