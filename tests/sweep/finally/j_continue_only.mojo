@fieldwise_init
struct W(Movable):
    var n: Int

    def __deinit__(deinit self):
        print("del", self.n)


def use(w: W):
    print("use", w.n)


def main():
    var a = W(5)
    for i in range(2):
        try:
            print("continue")
            continue
        finally:
            print("fin", i)
            use(a)
    print("end")
