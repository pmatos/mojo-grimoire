@fieldwise_init
struct W(Movable):
    var n: Int

    def fail(self) raises:
        print("raise", self.n)
        raise Error("m")

    def __add__(self, o: W) raises -> W:
        print("raise", self.n, o.n)
        raise Error("o")

    def __deinit__(deinit self):
        print("del", self.n)


def main():
    var a = W(1)
    try:
        W(2).fail()
    except:
        print("handler")
    print(a.n)
    print("end")
