@fieldwise_init
struct W(Movable):
    var n: Int

    def __deinit__(deinit self):
        print("del", self.n)


def use(w: W):
    print("use", w.n)


def f() -> Int:
    var i = 0
    while i < 5:
        i += 1
        var a = W(i)
        var b = W(10 * i)
        try:
            if i == 2:
                return i
        finally:
            print("fin")
            use(a)
        use(b)
    return -1


def main():
    print("got", f())
    print("end")
