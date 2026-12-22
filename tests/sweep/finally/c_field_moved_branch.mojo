@fieldwise_init
struct W(Movable):
    var n: Int

    def __deinit__(deinit self):
        print("del", self.n)


def use(w: W):
    print("use", w.n)


struct S(Movable):
    var w: W
    var v: W

    def __init__(out self):
        self.w = W(1)
        self.v = W(2)


def take(var w: W):
    print("take", w.n)


def f(k: Int) -> Int:
    var s = S()
    try:
        if k == 1:
            take(s.w^)
            return 1
    finally:
        print("fin")
        s.w = W(3)
    use(s.w)
    return 0


def main():
    print("got", f(1))
    print("got", f(0))
    print("end")
