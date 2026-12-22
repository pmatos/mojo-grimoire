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


def pair(var a: W, k: Int) -> W:
    return a^


def f() -> W:
    var a = W(1)
    try:
        return pair(a^, bad())
    except:
        print("handler")
        use(a)
    finally:
        print("fin")
    return W(3)


def main():
    var g = f()
    print("got", g.n)
    print("end")
