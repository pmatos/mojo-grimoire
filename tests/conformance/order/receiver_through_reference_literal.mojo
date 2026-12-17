@fieldwise_init
struct C(ImplicitlyCopyable):
    var n: Int

    def __deinit__(deinit self):
        print("del", self.n)


struct K(ImplicitlyCopyable):
    var v: Int

    def __init__(out self, v: Int):
        self.v = v

    def l(var self, x: List[Int]):
        print("l", self.v)

    def __deinit__(deinit self):
        print("del K", self.v)


def pick(ref a: K, ref b: K) -> ref [a, b] K:
    return a


struct W(Movable):
    var b: K
    var a: K

    def __init__(out self):
        self.b = K(2)
        self.a = K(1)

    def go(deinit self):
        pick(self.b, self.a).l([7])


def main():
    var w = W()
    w^.go()
