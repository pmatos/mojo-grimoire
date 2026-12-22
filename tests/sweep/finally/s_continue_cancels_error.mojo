@fieldwise_init
struct W(Movable):
    var n: Int

    def __deinit__(deinit self):
        print("del", self.n)


def use(w: W):
    print("use", w.n)


def bad() raises -> Int:
    print("raise")
    raise Error("e")


def f() raises -> Int:
    var a = W(1)
    for i in range(2):
        try:
            _ = bad()
        finally:
            print("fin", i)
            continue
    use(a)
    return 9


def main() raises:
    print("got", f())
