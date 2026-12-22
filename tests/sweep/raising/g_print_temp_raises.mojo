@fieldwise_init
struct W(Writable):
    var n: Int

    def __deinit__(deinit self):
        print("del", self.n)


def num(n: Int) raises -> Int:
    if n > 1:
        raise Error("e")
    return n


def main():
    for i in range(1, 3):
        try:
            print(W(i + 5), num(i))
        except e:
            print(e)
