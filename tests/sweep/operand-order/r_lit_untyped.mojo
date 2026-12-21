struct M(Movable):
    var a: Int
    def __init__(out self):
        self.a = 0
    def __getitem__(self, mut xs: List[Int]) -> Int:
        xs.append(1)
        print("get", len(xs))
        return 0
    def __setitem__(mut self, mut xs: List[Int], v: Int):
        print("set", v)
        self.a = v
struct MA(Movable):
    var a: Int
    def __init__(out self):
        self.a = 0
    def __getitem__(self, mut xs: List[Int]) -> Int:
        xs.append(1)
        print("aget", len(xs))
        return 0
    def __setitem__(mut self, mut xs: List[Int], v: Int):
        xs.append(2)
        print("aset", v, len(xs))
        self.a = v
struct T(TrivialRegisterPassable):
    var n: Int
    def __init__(out self, n: Int):
        self.n = n
struct MT(Movable):
    var a: Int
    def __init__(out self):
        self.a = 0
    def __getitem__(self, mut ts: List[T]) -> Int:
        ts.append(T(9))
        print("tget", len(ts))
        return 0
    def __setitem__(mut self, mut ts: List[T], v: Int):
        self.a = v
def two(a: Int, b: Int):
    print(a, b)
def eatv(var a: Int, var b: Int):
    print(a, b)
def inca(mut a: Int, b: Int):
    a += b
    print(a, b)
def incb(a: Int, mut b: Int):
    b += a
    print(a, b)
def mixv(mut a: Int, var b: Int):
    a += b
    print(a, b)
def inct(a: T, mut b: Int):
    print(a.n, b)
def incs(a: String, mut b: Int):
    print(a, b)
def lst(a: Int, b: List[Int]):
    print(a, b)
def lst2(b: List[Int], a: Int):
    print(b, a)
def f(a: Int) -> Int:
    return a
def rf(ref a: Int, b: Int):
    print(a, b)
def rf3(var a: Int, ref b: Int):
    print(a, b)
def rf2(a: Int, ref b: Int):
    print(a, b)
def main():
    var m = M()
    var ma = MA()
    var mt = MT()
    var xs: List[Int] = [3]
    var ys: List[Int] = [4, 6]
    var ts: List[T] = [T(1)]
    var ss: List[String] = ["s"]
    var w = [m[xs], xs[0]]
    print(w)
    print(len(xs), len(ys), len(ts))
