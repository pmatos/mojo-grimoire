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


def f(k: Int) raises -> Int:
    var a = W(1)
    var b = W(2)
    try:
        return bad() + b.n
    finally:
        print("fin")
        use(a)


def main():
    try:
        print(f(1))
    except:
        print("caught")
    print("end")
