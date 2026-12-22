@fieldwise_init
struct W(Movable):
    var n: Int

    def __deinit__(deinit self):
        print("del", self.n)


def main():
    var a = W(1)
    var b = W(2)
    try:
        print("body", b.n)
        raise Error("k")
    except:
        a = b^
    print("end", a.n)
