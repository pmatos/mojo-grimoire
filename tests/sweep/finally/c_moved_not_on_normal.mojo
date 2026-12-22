@fieldwise_init
struct W(Movable):
    var n: Int

    def __deinit__(deinit self):
        print("del", self.n)


def use(w: W):
    print("use", w.n)


def take(var w: W):
    print("take", w.n)


def f(k: Int) -> Int:
    var a = W(1)
    try:
        if k == 1:
            take(a^)
            return 1
    finally:
        print("fin")
    use(a)
    return 0


def main():
    print("got", f(1))
    print("got", f(0))
    print("end")
