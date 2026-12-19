@fieldwise_init
struct W(Movable):
    var n: Int

    def __deinit__(deinit self):
        print("del", self.n)


def bad() raises -> Int:
    print("raise")
    raise Error("e")


def use(w: W):
    print("use", w.n)


def eat(var w: W):
    print("eat", w.n)


def eat_r(var w: W) raises:
    print("eat_r", w.n)
    raise Error("r")


def eat2(var w: W, k: Int):
    print("eat2", w.n, k)


def eat2b(k: Int, var w: W):
    print("eat2b", k, w.n)


def main():
    var x = W(1)
    try:
        try:
            _ = bad()
        except:
            eat(x^)
            raise Error("again")
    except:
        use(x)
    print("end")
