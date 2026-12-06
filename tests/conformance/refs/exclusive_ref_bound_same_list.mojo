def pick(ref a: List[Int], ref b: List[Int], first: Bool) -> ref [a, b] List[Int]:
    if first:
        return a
    return b


def main():
    var xs: List[Int] = [1, 2]
    ref r = pick(xs, xs, True)
    print(len(r))
