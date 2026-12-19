def bad() raises -> Int:
    print("raise")
    raise Error("e")


@fieldwise_init
struct W(Movable):
    var n: Int

    def go(mut self, var p: W) raises:
        var a = W(7)
        _ = bad()
        print(self.n, p.n, a.n)

    def __deinit__(deinit self):
        print("del", self.n)


def main():
    var w = W(1)
    try:
        w.go(W(2))
    except:
        print("caught")
    print(w.n)
    print("end")
