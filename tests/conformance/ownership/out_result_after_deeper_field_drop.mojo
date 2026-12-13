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
struct V(Movable):
    var w: W

def fill(mut x: V, out r: C):
    x.w.a.n = C(2)
    r = C(3)

def main():
    var x = V(W(U(C(1))))
    var r = fill(x)
    print(x.w.a.n.id, r.id)
