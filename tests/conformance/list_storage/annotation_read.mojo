def show(xs: List[Int]):
    xs._annotate_delete()
    xs._annotate_new()
    xs._annotate_shrink(3)


def main():
    var xs: List[Int] = [1, 2, 3]
    show(xs)
    print(xs, xs._len, xs.capacity())
