@fieldwise_init
struct W(Movable):
    var n: Int

    def __deinit__(deinit self):
        print("del", self.n)


def use(w: W):
    print("use", w.n)


def take(var w: W):
    print("take", w.n)


def f(mut a: W, k: Int) -> Int:
    try:
        if k == 1:
            take(a^)
            return 1
    finally:
        print("fin")
        a = W(2)
    return 0


def main():
    var a = W(1)
    print("got", f(a, 1))
    use(a)
    print("end")
