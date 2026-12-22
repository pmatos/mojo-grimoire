@fieldwise_init
struct W(Movable):
    var n: Int

    def __deinit__(deinit self):
        print("del", self.n)


def use(w: W):
    print("use", w.n)


def take(var w: W):
    print("take", w.n)


def f(mut a: W) -> Int:
    try:
        take(a^)
        return 1
    finally:
        print("fin")
        a = W(2)


def main():
    var a = W(1)
    print("got", f(a))
    use(a)
    print("end")
