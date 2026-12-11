def f(xs: List[Int]):
    ref r = xs.unsafe_get(0)
    r = 3

def main():
    var xs: List[Int] = [1, 5]
    f(xs)
