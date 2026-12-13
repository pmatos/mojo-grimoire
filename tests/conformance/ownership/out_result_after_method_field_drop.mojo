@fieldwise_init
struct C(Movable):
    var id: Int

    def __deinit__(deinit self):
        print("drop", self.id)

@fieldwise_init
struct U(Movable):
    var n: C

struct H(Movable):
    var w: U

    def __init__(out self):
        self.w = U(C(1))

    def fill(mut self, out r: C):
        self.w.n = C(2)
        r = C(3)

def main():
    var h = H()
    var r = h.fill()
    print(h.w.n.id, r.id)
