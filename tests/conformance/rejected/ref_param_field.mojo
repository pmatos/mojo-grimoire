@fieldwise_init
struct S(Movable):
    var a: List[Int]
def g(ref x: List[Int]) -> Int: return len(x)
def f(ref s: S):
    ref r = s.a[0]
    var n = g(s.a)
    print(r, n)
def main():
    var s = S([1])
    f(s)
