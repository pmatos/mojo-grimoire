@fieldwise_init
struct W(Movable):
    var n: Int

    def __deinit__(deinit self):
        print("del", self.n)


def f() -> Int:
    var a = W(1)
    var b = W(2)
    try:
        a = W(11)
        return a.n
    finally:
        print("fin", a.n)


def main():
    print("got", f())
    print("end")
