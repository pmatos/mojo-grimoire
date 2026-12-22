def g(var l: List[Int]):
    print(l[0])

def main():
    var xs: List[Int] = [1, 2, 3]
    var a = xs[1:]
    g(xs.copy())
    print(a)
