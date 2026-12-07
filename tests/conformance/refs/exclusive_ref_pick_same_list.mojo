def pick(ref a: List[Int], ref b: List[Int], first: Bool) -> ref [a, b] List[Int]:
    if first:
        return a
    return b


def n(mut ys: List[Int]) -> Int:
    return len(ys)


def main():
    var xs: List[Int] = [1, 2]
    print(n(pick(xs, xs, True)))
