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

def fill(mut x: W, c: Bool, out r: C):
    x.a.n = C(2)
    var i = 0
    while i < 2:
        if c:
            break
        i += 1
    r = C(4)

def main():
    var x = W(U(C(1)))
    var r = fill(x, True)
    print(x.a.n.id, r.id)
    var y = W(U(C(10)))
    var s = fill(y, False)
    print(y.a.n.id, s.id)
