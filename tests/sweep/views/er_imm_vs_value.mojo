def f(xs: List[Int]):
    xs[0:][0] = nope

def main():
    f([1])
