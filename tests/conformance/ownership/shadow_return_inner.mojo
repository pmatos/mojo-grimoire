@fieldwise_init
struct D(Movable):
    var v: Int
    def __del__(deinit self):
        print("del", self.v)

def consume(var d: D):
    print("consume", d.v)

def f(c: Bool) -> D:
    var x = D(1)
    if c:
        var x = D(2)
        return x^
    return x^


def main():
    var a = f(True)
    print("got", a.v)
    var b = f(False)
    print("got", b.v)
