# A subscript read late, as an argument of a list method that reads its
# argument in place, keeps the temporary or the place that its getter
# returns. The bounds of a slice are read in order, and so is a place in a
# one-element literal beside a subscript read late.
struct S(Equatable, ImplicitlyCopyable):
    var v: Int

    def __init__(out self, v: Int):
        self.v = v

    def __deinit__(deinit self):
        print("del", self.v)

    def __eq__(self, other: Self) -> Bool:
        print("eq", self.v, other.v)
        return self.v == other.v


struct Make(Movable):
    var n: Int

    def __init__(out self):
        self.n = 0

    def __getitem__(self, i: Int) -> S:
        print("make", i)
        return S(i)

    def __setitem__(mut self, i: Int, v: S):
        self.n = i


struct Count(Movable):
    var a: Int

    def __init__(out self):
        self.a = 1

    def __getitem__(mut self, i: Int) -> Int:
        self.a += 1
        return i

    def __setitem__(mut self, i: Int, v: Int):
        self.a = v


struct Same(Movable):
    var n: Int

    def __init__(out self):
        self.n = 0

    def __getitem__(self, ref x: List[S]) -> ref[x] List[S]:
        return x

    def __setitem__(mut self, ref x: List[S], v: Int):
        self.n = v


struct Step(Movable):
    var n: Int

    def __init__(out self):
        self.n = 0

    def __getitem__(self, mut k: Int) -> Int:
        k += 1
        return k

    def __setitem__(mut self, mut k: Int, v: Int):
        self.n = v


def up(mut k: Int) -> Int:
    k += 1
    return k


def main():
    var g = Make()
    var ss: List[S] = [S(1)]
    print(ss.count(g[7]))
    print(ss.__contains__(g[1]))
    ss.resize(2, g[3])
    print("--")
    var m = Count()
    var xs: List[Int] = [0]
    xs.resize(m[3], m.a)
    print(xs)
    print("--")
    var h = Same()
    var tss: List[List[S]] = [[S(4)], [S(5)]]
    print(tss.count(h[tss[0]]))
    var w = Count()
    var t = S(6)
    tss.resize(w[1], [t])
    print("--")
    var r = Step()
    var ys: List[Int] = [1, 2, 3, 4, 5]
    var k = 1
    print(ys[k:r[k]:1])
    print(ys[k:5:r[k]])
    k = 1
    print(ys[k:up(k):1])
    print("--")
    k = 1
    ys.swap_elements([k], r[k])
    print(ys)
    k = 1
    ys.insert([k], r[k])
    print(ys)
    k = 1
    ys.unsafe_set([k], r[k])
    print(ys)
    k = 4
    ys.resize(r[k], [k])
    print(ys)
    k = 1
    ys.resize([k], r[k])
    print(ys)
    k = 1
    ys.resize([k], up(k))
    print(ys)
    print("end")
