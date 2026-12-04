@fieldwise_init
struct W(Movable):
    var i: Int

    def __deinit__(deinit self):
        print(self.i)


def probe(flag: Bool):
    var w = W(7)
    if flag:
        return
    else:
        return
    print(w.i)


def main():
    probe(True)
