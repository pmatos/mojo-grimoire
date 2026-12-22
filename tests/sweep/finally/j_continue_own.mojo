@fieldwise_init
struct W(Movable):
    var n: Int

    def __deinit__(deinit self):
        print("del", self.n)


def use(w: W):
    print("use", w.n)


def main():
    for i in range(3):
        var a = W(i)
        var b = W(10 + i)
        try:
            if i == 1:
                print("continue")
                continue
            print("on")
        finally:
            print("fin")
            use(a)
        use(b)
    print("end")
