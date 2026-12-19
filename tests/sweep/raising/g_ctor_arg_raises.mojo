@fieldwise_init
struct W(Movable):
    var n: Int

    def __deinit__(deinit self):
        print("del", self.n)


def bad() raises -> Int:
    print("raise")
    raise Error("e")


@fieldwise_init
struct P(Movable):
    var a: W
    var b: Int


def main():
    try:
        var p = P(W(1), bad())
        print(p.a.n)
    except:
        print("handler")
    print("end")
