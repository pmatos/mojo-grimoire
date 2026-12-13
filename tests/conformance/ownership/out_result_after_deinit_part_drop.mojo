@fieldwise_init
struct C(Movable):
    var id: Int

    def __deinit__(deinit self):
        print("drop", self.id)

@fieldwise_init
struct U(Movable):
    var n: C

struct P(Movable):
    var a: U
    var b: C

    def __init__(out self):
        self.a = U(C(1))
        self.b = C(2)

    def consume(deinit self, out r: C):
        self.a.n = C(4)
        r = C(3)
        print("in", self.a.n.id)

def main():
    var p = P()
    var r = p^.consume()
    print(r.id)
