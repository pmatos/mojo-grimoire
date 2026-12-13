def pick(ref x: List[Int], var y: List[Int]) -> ref [x, y] List[Int]:
    return x


def main():
    var xs: List[Int] = [1, 2]
    ref r = pick(xs, [1])
    xs.append(3)
    print(len(xs))
