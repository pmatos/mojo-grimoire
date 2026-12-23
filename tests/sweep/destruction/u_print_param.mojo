@fieldwise_init
struct W(Movable, Writable):
    var n: Int

    def __deinit__(deinit self):
        print("del", self.n)


def show(var p: W):
    print(W(1), p)
    print("end")


def main():
    show(W(2))
