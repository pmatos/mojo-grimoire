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


def main():
    var x = W(1)
    var k = 0
    try:
        if k == 0:
            raise Error("s")
        eat(x^)
    except:
        print("handler")
    finally:
        use(x)
    print("end")
