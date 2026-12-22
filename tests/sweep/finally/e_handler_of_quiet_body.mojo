@fieldwise_init
struct W(Movable):
    var n: Int

    def __deinit__(deinit self):
        print("del", self.n)


def f() -> W:
    var b = W(2)
    try:
        for i in range(2):
            print("s", i)
        return W(11)
    except:
        print(b.n)
    return W(12)


def main():
    var g = f()
    print("got", g.n)
    print("end")
