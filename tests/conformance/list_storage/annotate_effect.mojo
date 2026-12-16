def n() -> Int:
    print(7)
    return 2


def main():
    var xs: List[Int] = [1, 2, 3]
    xs.reserve(5)
    xs._annotate_increase(n())
    xs._annotate_shrink(5)
    print(xs, xs._len, xs.capacity())
