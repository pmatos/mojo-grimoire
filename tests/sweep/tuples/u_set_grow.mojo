def g(mut xs: List[Int]) -> Int:
    xs.append(9)
    return 5


def main():
    var xs: List[Int] = [1, 2]
    xs[0], xs[1] = (g(xs), 6)
    print(xs)
