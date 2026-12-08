def g(ref x: List[Int]) -> Int: return len(x)
def f(ref w: List[Int]):
    print(w[0], g(w))
def main():
    var w: List[Int] = [1]
    f(w)
