@fieldwise_init
struct W(Movable):
    var n: Int

    def __deinit__(deinit self):
        print("del", self.n)


def bad() raises -> Int:
    print("raise")
    raise Error("e")


def f(n: Int) -> W:
    var w = W(n)
    try:
        if n == 5:
            _ = bad()
    except:
        print("handler")
    else:
        print("else")
        return w^
    finally:
        print("fin")
    return W(9)


def main():
    var g = f(2)
    print("got", g.n)
    var h = f(5)
    print("got", h.n)
    print("end")
