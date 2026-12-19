@fieldwise_init
struct W(Movable):
    var n: Int

    def __deinit__(deinit self):
        print("del", self.n)


def main():
    var a = W(1)
    var b = W(2)
    try:
        raise Error(String(a.n))
    except e:
        print("handler", e)
    print(b.n)
    print("end")
