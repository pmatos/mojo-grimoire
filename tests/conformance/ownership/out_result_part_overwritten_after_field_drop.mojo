@fieldwise_init
struct C(Movable):
    var id: Int

    def __deinit__(deinit self):
        print("drop", self.id)

@fieldwise_init
struct U(Movable):
    var n: C

@fieldwise_init
struct W(Movable):
    var a: U

@fieldwise_init
struct Q(Movable):
    var a: C
    var b: C

def fill(mut x: W, out r: Q):
    x.a.n = C(2)
    r = Q(C(3), C(4))
    r.a = C(5)

def main():
    var x = W(U(C(1)))
    var r = fill(x)
    print(x.a.n.id, r.a.id, r.b.id)
