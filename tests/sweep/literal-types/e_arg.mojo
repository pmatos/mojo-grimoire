def f(xs: List[Int8]) -> Int8:
    return xs[0] + xs[1]


def g(x: Float32) -> Float32:
    return x * 3


def main():
    print(f([100, 100]), g(1), g(0.1))
