@fieldwise_init
struct W(Movable):
    var n: Int

    def __deinit__(deinit self):
        print("del", self.n)


def main():
    var v = W(1)
    try:
        try:
            print("body")
        except e:
            print("inner", e)
    except:
        print("caught", v.n)
    else:
        print("else")
    print("end")
