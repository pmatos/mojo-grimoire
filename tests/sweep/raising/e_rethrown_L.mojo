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


def quiet():
    print("quiet")


def main():
    var x = W(1)
    var k = 0
    try:
        try:
            maybe(1)
        except:
            print("inner")
            raise Error("re")
        print("after")
    except:
        use(x)
    print("end")
