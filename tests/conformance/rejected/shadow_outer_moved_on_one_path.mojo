@fieldwise_init
struct D(Movable):
    var v: Int
    def __del__(deinit self):
        print("del", self.v)

def consume(var d: D):
    print("consume", d.v)

def f(c: Bool):
    var x = D(1)
    if c:
        consume(x^)
        var x = D(5)
        print("in", x.v)
    print("out", x.v)


def main():
    f(True)
