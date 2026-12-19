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


def f() raises:
    var h = W(1)
    var t = W(2)
    var l = W(3)
    try:
        var i = W(4)
        _ = bad()
        use(i)
    except:
        print("handler")
        use(h)
        raise Error("again")
    else:
        use(l)
    finally:
        print("finally")
        use(l)
    use(t)


def main():
    try:
        f()
    except:
        print("caught")
    print("end")
