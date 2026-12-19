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


def f(mut x: W) raises:
    try:
        eat(x^)
        _ = bad()
        x = W(2)
    except:
        x = W(3)
        raise Error("again")


def main():
    var y = W(1)
    try:
        f(y)
    except:
        print("caught")
    use(y)
