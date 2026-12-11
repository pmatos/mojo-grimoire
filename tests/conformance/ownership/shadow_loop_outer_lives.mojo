@fieldwise_init
struct D(Movable):
    var v: Int
    def __del__(deinit self):
        print("del", self.v)

def consume(var d: D):
    print("consume", d.v)

def main():
    var x = D(1)
    var i = 0
    while i < 2:
        print("o", x.v)
        var x = D(10 + i)
        print("i", x.v)
        i += 1
    print("end")
