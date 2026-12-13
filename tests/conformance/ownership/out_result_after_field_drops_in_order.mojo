@fieldwise_init
struct C(Movable):
    var id: Int

    def __deinit__(deinit self):
        print("drop", self.id)

@fieldwise_init
struct Q(Movable):
    var a: C
    var b: C

def fill(mut x: Q, mut y: Q, out r: C):
    x.a = C(5)
    x.b = C(6)
    y.a = C(7)
    r = C(3)

def main():
    var x = Q(C(1), C(2))
    var y = Q(C(8), C(9))
    var r = fill(x, y)
    print(x.a.id, x.b.id, y.a.id, r.id)
