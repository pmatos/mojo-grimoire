def f(xs: List[Int]):
    xs.unsafe_set(0, 1)

def main():
    var xs: List[Int] = [4, 2]
    f(xs)
