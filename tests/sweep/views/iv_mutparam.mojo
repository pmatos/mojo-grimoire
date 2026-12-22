def g(mut l: List[Int]):
    l[1] = 7

def main():
    var xs: List[Int] = [1, 2, 3]
    var a = xs[1:]
    g(xs)
    print(a)
