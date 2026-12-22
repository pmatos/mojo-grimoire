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
            return 5
        print("on")
    finally:
        print("fin")
        take(a^)
        a = W(2)
        print("fin2")
    use(a)
    return 6


def main():
    print("got", f(0))
    print("got", f(1))
    print("end")
