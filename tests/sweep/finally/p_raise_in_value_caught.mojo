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


def f(k: Int) -> Int:
    var a = W(1)
    try:
        return bad()
    except:
        print("handler")
    finally:
        print("fin")
        use(a)
    return 3


def main():
    print("got", f(1))
    print("end")
