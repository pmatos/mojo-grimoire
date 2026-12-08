def g(ref x: List[Int]) -> Int: return len(x)
def f(ref w: List[Int]):
    ref r = w
    ref s = r[0]
    var n = g(r)
    print(s, n)
def main():
    var w: List[Int] = [1]
    f(w)
