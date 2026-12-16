def show(xs: List[Int]):
    xs._unsafe_assume_destroyed_and_deallocate()


def main():
    var xs: List[Int] = [1, 2, 3]
    show(xs)
