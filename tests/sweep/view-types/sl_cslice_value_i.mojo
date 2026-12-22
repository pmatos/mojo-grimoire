from std.builtin.builtin_slice import ContiguousSlice, StridedSlice


def main():
    var xs: List[Int] = [1, 2, 3]
    var s = ContiguousSlice(0, 2, None)
    print(xs[s])
