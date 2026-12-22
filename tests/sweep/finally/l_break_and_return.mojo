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
    var c = W(3)
    for i in range(3):
        try:
            if i == k:
                return i
            if i == 1:
                break
            if k == 7:
                continue
        finally:
            print("fin", i)
            use(a)
        use(b)
    use(c)
    return 9


def main():
    print("got", f(0))
    print("got", f(5))
    print("got", f(7))
    print("end")
