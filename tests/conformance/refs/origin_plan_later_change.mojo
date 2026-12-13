def identity(ref x: Int) -> ref[x] Int:
    return x


def grow(mut xs: List[Int]) -> Int:
    xs.append(9)
    return 3


def main():
    var xs: List[Int] = [1, 2]
    print(identity(identity(xs[0])), grow(xs))
