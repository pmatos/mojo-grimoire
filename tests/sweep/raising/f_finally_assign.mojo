@fieldwise_init
struct W(Movable):
    var n: Int

    def __deinit__(deinit self):
        print("del", self.n)


def take(var w: W):
    print("take", w.n)


def main() raises:
    var v = W(1)
    try:
        print(v.n)
    finally:
        v = W(2)
    take(v^)
