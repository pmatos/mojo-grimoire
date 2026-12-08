@fieldwise_init
struct S(Movable):
    var a: List[Int]
    def m(ref self) -> Int: return len(self.a)
def f(ref s: S):
    ref r = s.a[0]
    var n = s.m()
    print(r, n)
def main():
    var s = S([1])
    f(s)
