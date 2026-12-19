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


def main():
    var a = W(1)
    try:
        var b = W(2)
        try:
            var c = W(3)
            _ = bad()
            use(c)
            use(b)
        except:
            print("inner")
            var d = W(4)
            use(d)
            raise Error("again")
        use(b)
    except:
        print("outer")
    use(a)
    print("end")
