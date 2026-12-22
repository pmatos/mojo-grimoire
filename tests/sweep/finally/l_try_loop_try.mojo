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
        for i in range(3):
            try:
                if i == 1:
                    return i
            finally:
                print("inner", i)
                use(b)
    finally:
        print("outer")
        use(a)
    return 9


def main():
    print("got", f())
    print("end")
