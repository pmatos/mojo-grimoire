@fieldwise_init
struct W(Movable):
    var n: Int

    def __deinit__(deinit self):
        print("del", self.n)


def use(w: W):
    print("use", w.n)


def main():
    var a = W(7)
    var b = W(8)
    var c = W(9)
    for i in range(3):
        try:
            if i == 1:
                print("continue")
                continue
            print("on")
        finally:
            print("fin")
            use(a)
        use(b)
    use(c)
    print("end")
