@fieldwise_init
struct S(Movable):
    var x: Int
    var xs: List[Int]
    def __deinit__(deinit self):
        print("d", self.x)
    def __init__(out self, mut x: Int, xs: List[Int]):
        self.x = 7
        self.xs = [7]

@fieldwise_init
struct W:
    var n: Int

def f(mut m: Int) -> Int:
    var s = S(m, [1])
    return s.x

def g(var m: Int) -> Int:
    var s = S(m, [1])
    return s.x

def main():
    var s0 = S(4, [1])
    print(s0.x)
    var k = 4
    var s1 = S(k, [1])
    print(s1.x)
    var w = W(3)
    var s2 = S(w.n, [1])
    print(s2.x)
    ref r = k
    var s3 = S(r, [1])
    print(s3.x)
    print(f(k))
    print(g(k))
    var ys = [1, 2]
    var s4 = S(ys[0], [1])
    print(s4.x)
    var s6 = S(k + 0, [1])
    print(s6.x)
