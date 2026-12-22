@fieldwise_init
struct W(Movable):
    var n: Int

    def __deinit__(deinit self):
        print("del", self.n)


def use(w: W):
    print("use", w.n)


def eat(var w: W):
    print("eat", w.n)


def f() -> W:
    var x = W(1)
    try:
        return x
    finally:
        print("fin")
        return W(5)


def main():
    use(f())
