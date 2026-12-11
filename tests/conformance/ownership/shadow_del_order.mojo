@fieldwise_init
struct D(Movable):
    var v: Int
    def __del__(deinit self):
        print("del", self.v)

def consume(var d: D):
    print("consume", d.v)

def main():
    var x = D(1)
    var y = D(5)
    if True:
        var x = D(2)
        var y = D(6)
        print("in", y.v, x.v)
    print("out", x.v, y.v)
