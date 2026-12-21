struct D(Copyable, Movable):
    var n: Int
    def __init__(out self, n: Int):
        self.n = n
        print("D", n)
    def __del__(deinit self):
        print("del", self.n)
struct MX(Movable):
    var a: Int
    def __init__(out self):
        self.a = 0
    def __getitem__(self, ref i: Int) -> Int:
        return i
    def __setitem__(mut self, mut i: Int, v: Int):
        i += 100
        self.a = v
struct MXL(Movable):
    var a: Int
    def __init__(out self):
        self.a = 0
    def __getitem__(self, ref l: List[Int]) -> Int:
        return len(l)
    def __setitem__(mut self, mut l: List[Int], v: Int):
        l.append(v)
        self.a = v
struct MIP(Movable):
    var a: Int
    def __init__(out self):
        self.a = 0
    def __getitem__(self, i: Int) -> Int:
        return i
    def __setitem__(mut self, i: Int, v: Int):
        self.a = v
struct MD(Movable):
    var a: Int
    def __init__(out self):
        self.a = 0
    def __getitem__(self, ref d: D) -> Int:
        print("mdget", d.n)
        return d.n
    def __setitem__(mut self, ref d: D, v: Int):
        self.a = v
struct GDD(Movable):
    var a: Int
    def __init__(out self):
        self.a = 0
    def __getitem__(self, d: D) -> D:
        print("gddget", d.n)
        return D(d.n + 10)
    def __setitem__(mut self, d: D, v: D):
        self.a = v.n
struct GL(Movable):
    var l: List[Int]
    def __init__(out self):
        self.l = [5]
    def __getitem__(mut self, i: Int) -> Int:
        self.l.append(i)
        print("glget", len(self.l))
        return 0
    def __setitem__(mut self, i: Int, v: Int):
        self.l[0] = v
struct H(Movable):
    var d: D
    def __init__(out self, n: Int):
        self.d = D(n)
    def __getitem__(ref self, i: Int) -> ref[self] D:
        print("hget", i)
        return self.d
    def __setitem__(mut self, i: Int, var v: D):
        self.d = v^
struct GRet(Movable):
    var a: Int
    def __init__(out self):
        self.a = 0
    def __getitem__(self, ref d: D) -> ref[d] D:
        print("gretget", d.n)
        return d
    def __setitem__(mut self, ref d: D, v: Int):
        self.a = v
def eat(var h: H) -> Int:
    print("eat", h.d.n)
    return 1
def inca(mut a: Int, b: Int):
    a += b
    print(a, b)
def two(a: Int, b: Int):
    print(a, b)
def peek(d: D) -> Int:
    print("peek", d.n)
    return d.n
def incx(mut a: Int, b: Int):
    a += b
def incx(mut a: Int, b: String):
    a += 1
struct W(Movable):
    var a: Int
    def __init__(out self, mut a: Int, b: Int):
        a += b
        self.a = a
    def m(self, mut a: Int, b: Int):
        a += b
struct GI(Movable):
    var a: Int
    def __init__(out self):
        self.a = 0
    def __getitem__(self, i: Int) -> Int:
        return i
    def __setitem__(mut self, mut i: Int, v: Int):
        i += 1
        self.a = v
def eatk(var k: Int) -> Int:
    return k
def ginc[T: AnyType](mut a: Int, b: Int):
    a += b
def main():
    var mx = MX()
    var mxl = MXL()
    var mip = MIP()
    var md = MD()
    var gdd = GDD()
    var gl = GL()
    var gr = GRet()
    var k = 5
    var g = GI()
    inca(g[k], 1)
    print(k)
    print("end")
