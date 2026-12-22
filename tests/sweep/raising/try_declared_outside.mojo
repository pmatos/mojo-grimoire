@fieldwise_init
struct W(Movable):
    var n: Int

    def __deinit__(deinit self):
        print("del", self.n)


def bad() raises:
    raise Error("e")


def main():
    var q: W
    try:
        q = W(1)
        bad()
        print("use", q.n)
    except:
        print("caught")
    print("end")
