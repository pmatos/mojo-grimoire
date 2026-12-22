@fieldwise_init
struct W(Movable):
    var n: Int

    def __deinit__(deinit self):
        print("del", self.n)


def yes(n: Int) -> Bool:
    return n > 0


def main():
    try:
        var q = W(1)
        for _ in range(2):
            if yes(1):
                print("raise")
                raise Error("k")
        print("use", q.n)
    except:
        print("handler")
