def g(ref x: List[Int]) -> Int: return len(x)
def f(ref w: List[Int]):
    ref r = w[0]
    var n = g(w)
    print(r, n)
def main():
    var w: List[Int] = [1]
    f(w)
