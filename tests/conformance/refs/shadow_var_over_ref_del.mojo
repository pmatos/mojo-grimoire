@fieldwise_init
struct D(Movable):
    var v: Int
    def __del__(deinit self):
        print("del", self.v)

def consume(var d: D):
    print("consume", d.v)

def main():
    var x = D(1)
    ref r = x
    if True:
        var r = D(2)
        print("in", r.v)
    print("out", r.v)
