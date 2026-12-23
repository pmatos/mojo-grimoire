struct D(Movable):
    var a: Int

    def __init__(out self, a: Int):
        self.a = a

    def __deinit__(deinit self):
        print("del", self.a)


def may(n: Int) raises:
    if n == 0:
        raise Error("e")


def main():
    var d = D(1)
    try:
        may(1)
    except:
        print("handler", d.a)
    else:
        print("else", d.a + 1)
    print("end")
