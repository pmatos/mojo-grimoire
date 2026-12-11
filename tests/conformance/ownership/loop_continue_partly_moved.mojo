struct D:
    var n: Int
    def __init__(out self, n: Int):
        self.n = n
    def __deinit__(deinit self):
        print("del", self.n)

@fieldwise_init
struct P(Movable):
    var a: D
    var b: D

def take(var d: D):
    print("take", d.n)

def main():
    var i = 0
    while i < 2:
        i += 1
        var p = P(D(i), D(10 + i))
        take(p.a^)
        if i == 1:
            continue
        print("end", p.b.n)
    print("after")
