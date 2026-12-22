@fieldwise_init
struct W(Movable):
    var n: Int

    def __deinit__(deinit self):
        print("del", self.n)


@fieldwise_init
struct P(Movable):
    var w: W
    var b: Int


def main():
    var p = P(W(1), 5)
    try:
        try:
            p.w.n = 3
            if p.w.n > p.b - 4:
                raise Error("k")
        except:
            print("caught")
    except:
        print("never")
    else:
        p.w = W(2)
    print(p.b, p.w.n)
