def grow(mut xs: List[Int]) -> Int:
    xs.append(9)
    print("grow", len(xs))
    return 0


def main():
    var xs: List[Int] = [1]
    print([[xs[0]], [grow(xs)]])
    print(len(xs))
