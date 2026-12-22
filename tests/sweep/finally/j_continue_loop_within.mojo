@fieldwise_init
struct W(Movable):
    var n: Int

    def __deinit__(deinit self):
        print("del", self.n)


def use(w: W):
    print("use", w.n)


def main():
    var a = W(1)
    try:
        for i in range(3):
            if i == 1:
                continue
            print("on", i)
    finally:
        print("fin")
        use(a)
    print("end")
