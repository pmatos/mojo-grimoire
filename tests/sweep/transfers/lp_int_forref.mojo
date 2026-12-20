struct T(ImplicitlyCopyable):
    var n: Int

    def __init__(out self, n: Int):
        self.n = n

    def __deinit__(deinit self):
        print("del", self.n)


@fieldwise_init
struct P(Movable):
    var t: T

def main():
    var xs: List[Int] = [1, 2]
    for ref e in xs:
        e += 10
        print(e)
    print(xs[0], xs[1])
