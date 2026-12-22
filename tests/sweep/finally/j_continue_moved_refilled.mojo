@fieldwise_init
struct W(Movable):
    var n: Int

    def __deinit__(deinit self):
        print("del", self.n)


def use(w: W):
    print("use", w.n)


def take(var w: W):
    print("take", w.n)


def main():
    var a = W(5)
    for i in range(2):
        try:
            if i == 0:
                take(a^)
                continue
        finally:
            print("fin")
            a = W(20 + i)
    use(a)
    print("end")
