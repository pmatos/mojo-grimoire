@fieldwise_init
struct W(Movable):
    var n: Int

    def __deinit__(deinit self):
        print("del", self.n)


def use(w: W):
    print("use", w.n)


def f() -> Int:
    var a = W(1)
    for i in range(3):
        var b = W(10 + i)
        for j in range(3):
            try:
                if i == 1 and j == 1:
                    return i + j
            finally:
                print("fin", i, j)
        use(b)
    use(a)
    return 9


def main():
    print("got", f())
    print("end")
