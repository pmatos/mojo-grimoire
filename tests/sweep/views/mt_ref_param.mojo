def f(ref xs: List[Int]):
    xs[1:][0] = 4

def main():
    var xs: List[Int] = [1, 2]
    f(xs)
    print(xs)
