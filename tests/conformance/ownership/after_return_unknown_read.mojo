@fieldwise_init
struct W(Movable):
    var i: Int

    def __deinit__(deinit self):
        print(self.i)


def probe(flag: Bool):
    var w = W(7)
    return
    print(missing)


def main():
    probe(True)
