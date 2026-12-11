@fieldwise_init
struct D(Movable):
    var v: Int
    def __del__(deinit self):
        print("del", self.v)

def consume(var d: D):
    print("consume", d.v)

def main():
    var x = D(1)
    if True:
        var x = D(2)
        consume(x^)
        print("after-consume")
    print("out", x.v)
