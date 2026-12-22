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
    var c = W(3)
    try:
        var i = W(4)
        var j = W(5)
        print("try")
        return 7
    finally:
        print("fin")
        use(b)


def main():
    print("got", f())
    print("end")
