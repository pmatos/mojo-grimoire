@fieldwise_init
struct K(ImplicitlyCopyable):
    var n: Int

    def __deinit__(deinit self):
        print("del K", self.n)


struct S(Movable):
    var a: Int

    def __init__(out self):
        self.a = 0

    def __getitem__(self, i: Int) -> Int:
        print("sget", i)
        return self.a

    def __setitem__(mut self, i: Int, v: Int):
        print("sset", i, v)
        self.a = v


def eat(mut x: Int, var k: K):
    x += 1
    print("eat", x, k.n)


def main():
    var s = S()         # its getter prints "sget" and its index; it has a setter
    var k = K(7)        # its destructor prints "del K" and its field
    eat(s[1], k)        # eat(mut x: Int, var k: K) adds 1 to x and prints both
    print(s.a)
