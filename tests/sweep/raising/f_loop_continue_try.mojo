@fieldwise_init
struct W(Movable):
    var n: Int

    def __deinit__(deinit self):
        print("del", self.n)


def use(w: W):
    print("use", w.n)


def maybe(k: Int) raises:
    print("maybe", k)
    if k == 1:
        raise Error("m")


def main():
    var a = W(9)
    for i in range(3):
        try:
            var u = W(i + 10)
            maybe(i)
            use(u)
        except:
            print("caught", i)
            continue
        print("next", i)
    use(a)
    print("end")
